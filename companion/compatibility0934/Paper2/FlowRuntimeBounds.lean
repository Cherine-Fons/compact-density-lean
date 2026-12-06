import Paper2.FlowEdmondsKarp
import Paper2.BranchSizeBounds

/-!
Bounds for actual executable flow intermediates and epoch bookkeeping. Capacity
sums and bottlenecks are unreduced integers; only additions, subtractions and
comparisons occur during flow. The search epoch grows once per actual search.
-/

namespace Paper2
namespace Flow

theorem bottleneck_le_total_of_nonempty {entries : List (Entry V)}
    (path : List (Move entries)) (hne : path ≠ []) :
    bottleneck path ≤ capacitySum (network entries) := by
  obtain ⟨m, _, hm⟩ := bottleneck_attained path hne
  rw [hm]
  exact move_capacity_le_total m

theorem source_sink_path_nonempty {entries : List (Entry V)} (s t : V)
    (hst : s ≠ t) (path : List (Move entries)) (hp : IndexedPath entries s path t) :
    path ≠ [] := by
  intro he
  subst path
  cases hp
  exact hst rfl

/-- Even the arithmetic sum formed before the forward-capacity check has at
most twice the total input capacity. Successful writes satisfy the sharper
per-record bound by construction of Entry. -/
theorem augmentation_intermediate_bound {entries : List (Entry V)}
    (s t : V) (hst : s ≠ t) (path : List (Move entries))
    (hp : IndexedPath entries s path t) (e : Entry V) (he : e ∈ entries) :
    bottleneck path ≤ capacitySum (network entries) ∧
      e.amount + bottleneck path ≤ 2 * capacitySum (network entries) ∧
      e.amount - bottleneck path ≤ capacitySum (network entries) ∧
      e.arc.capacity - e.amount ≤ capacitySum (network entries) := by
  have hd := bottleneck_le_total_of_nonempty path (source_sink_path_nonempty s t hst path hp)
  have hf := flow_amount_le_total entries e he
  have hc := residual_capacity_le_total entries (forwardResidual e)
    (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
  exact ⟨hd, by omega, by omega, hc⟩

theorem visit_move_epoch {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) (m : Move entries)
    (st : QueueState n) : (visitMove records m st).memory.epoch = st.memory.epoch := by
  simp only [visitMove]
  split <;> rfl

theorem scan_moves_epoch {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) (ms : List (Move entries))
    (st : QueueState n) : (scanMoves records ms st).memory.epoch = st.memory.epoch := by
  induction ms generalizing st with
  | nil => rfl
  | cons m ms ih => rw [scanMoves, ih, visit_move_epoch]

theorem pop_queue_epoch {n : Nat} (st next : QueueState n) (v : Fin n)
    (h : popQueue st = some (v, next)) : next.memory.epoch = st.memory.epoch := by
  cases hfront : st.queue.front with
  | nil =>
    cases hback : st.queue.back.reverse with
    | nil => simp [popQueue, hfront, hback] at h
    | cons u us =>
      simp only [popQueue, hfront, hback, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
  | cons u us =>
    simp only [popQueue, hfront, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]

theorem queue_round_epoch {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) (table : Fin n → List (Move entries))
    (st next : QueueState n) (h : queueRound records table st = some next) :
    next.memory.epoch = st.memory.epoch := by
  cases hp : popQueue st with
  | none => simp [queueRound, hp] at h
  | some pair =>
    rcases pair with ⟨v, held⟩
    simp only [queueRound, hp, Option.map_some, Option.some.injEq] at h
    rw [← h]
    change (scanMoves records (table v) held).memory.epoch = _
    rw [scan_moves_epoch]
    exact pop_queue_epoch st held v hp

theorem queue_loop_epoch {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) (table : Fin n → List (Move entries))
    (fuel : Nat) (st : QueueState n) :
    (queueLoop records table fuel st).memory.epoch = st.memory.epoch := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    cases hr : queueRound records table st with
    | none => simp [queueLoop, hr]
    | some next =>
      simp only [queueLoop, hr]
      exact (ih next).trans (queue_round_epoch records table st next hr)

theorem queue_search_epoch {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (table : Fin n → List (Move entries)) (memory : EpochMemory n) :
    (queueSearchByNeighbors entries s table memory).2.epoch = memory.epoch+1 := by
  change (queueLoop (entrySnapshot entries) table n (beginQueue memory s)).memory.epoch = _
  rw [queue_loop_epoch]
  rfl

theorem queue_machine_epoch {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (memory : QueueMachineMemory n) :
    (runQueueMachine entries s memory).2.cells.epoch = memory.cells.epoch+1 := by
  apply queue_search_epoch

theorem flow_loop_epoch_bound {n : Nat} (s t : Fin n) (fuel : Nat)
    (entries : List (Entry (Fin n))) (memory : QueueMachineMemory n)
    (out : SolverOutput (queueSearchMachine n))
    (h : flowLoop (queueSearchMachine n) s t fuel entries memory = some out) :
    out.memory.cells.epoch ≤ memory.cells.epoch+fuel+1 := by
  induction fuel generalizing entries memory out with
  | zero =>
    by_cases hr : (runQueueMachine entries s memory).1.reached t = true
    · simp [flowLoop, queueSearchMachine, hr] at h
    · have ho : (⟨entries, (runQueueMachine entries s memory).1.reached,
          (runQueueMachine entries s memory).2⟩ : SolverOutput (queueSearchMachine n)) = out := by
        apply Option.some.inj
        simpa only [flowLoop, queueSearchMachine, hr, Bool.false_eq_true, ite_false] using h
      subst out
      simp [queue_machine_epoch]
  | succ fuel ih =>
    by_cases hr : (runQueueMachine entries s memory).1.reached t = true
    · cases hp : fastPredecessorPath (runQueueMachine entries s memory).1 s t with
      | none =>
        simp only [flowLoop, queueSearchMachine, hr, ite_true, hp] at h
        cases h
      | some path =>
        cases hu : fastAugmentPath path (fastBottleneck path) with
        | none =>
          simp only [flowLoop, queueSearchMachine, hr, ite_true, hp, hu] at h
          cases h
        | some middle =>
          have hrec : flowLoop (queueSearchMachine n) s t fuel middle
              (runQueueMachine entries s memory).2 = some out := by
            simpa only [flowLoop, queueSearchMachine, hr, ite_true, hp, hu] using h
          have hi := ih middle (runQueueMachine entries s memory).2 out hrec
          rw [queue_machine_epoch] at hi
          omega
    · have ho : (⟨entries, (runQueueMachine entries s memory).1.reached,
          (runQueueMachine entries s memory).2⟩ : SolverOutput (queueSearchMachine n)) = out := by
        apply Option.some.inj
        simpa only [flowLoop, queueSearchMachine, hr, Bool.false_eq_true, ite_false] using h
      subst out
      rw [queue_machine_epoch]
      omega

theorem edmonds_karp_epoch_bound {n : Nat} (arcs : List (Arc (Fin n))) (s t : Fin n)
    (out : SolverOutput (queueSearchMachine n)) (h : edmondsKarp arcs s t = some out) :
    out.memory.cells.epoch ≤ augmentationBudget n arcs.length+1 := by
  have he := flow_loop_epoch_bound s t _ _ _ out h
  simpa [queueSearchMachine, QueueMachineMemory.initial, EpochMemory.initial] using he

theorem runtime_nat_bit_bound (z K : Nat) (h : z ≤ K) : z.log2+1 ≤ K.log2+1 := by
  have hl := Paper2.log2_monotone_of_le h
  omega

theorem edmonds_karp_epoch_bits {n : Nat} (arcs : List (Arc (Fin n))) (s t : Fin n)
    (out : SolverOutput (queueSearchMachine n)) (h : edmondsKarp arcs s t = some out) :
    out.memory.cells.epoch.log2+1 ≤ (augmentationBudget n arcs.length+1).log2+1 :=
  runtime_nat_bit_bound _ _ (edmonds_karp_epoch_bound arcs s t out h)

end Flow
end Paper2
