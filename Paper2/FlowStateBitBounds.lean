import Paper2.FlowRuntimeBounds
import Paper2.FlowQueueCounts

/-! Bounds for every raw reusable search cell, including cells left over from
older epochs. These statements follow the actual discovery, scan and queue
transitions; they do not infer stale-cell bounds from current reachability. -/

namespace Paper2
namespace Flow

def EpochMemory.ValuesBounded {n : Nat} (memory : EpochMemory n) (E D : Nat) : Prop :=
  (∀ v, memory.distance v ≤ D) ∧
  ∀ v tag, readCell memory.predecessors v = some tag → tag.index < E

theorem initial_values_bounded (n E D : Nat) :
    (EpochMemory.initial n).ValuesBounded E D := by
  constructor
  · intro v
    simp [EpochMemory.initial, EpochMemory.distance, readCell]
  · intro v tag ht
    simp [EpochMemory.initial, readCell] at ht

theorem begin_values_bounded {n : Nat} (memory : EpochMemory n) (s : Fin n)
    (E D : Nat) (h : memory.ValuesBounded E D) :
    (memory.begin s).ValuesBounded E D := by
  constructor
  · intro v
    simp only [EpochMemory.begin, EpochMemory.distance, read_write]
    split
    · exact Nat.zero_le _
    · exact h.1 v
  · intro v tag ht
    simp only [EpochMemory.begin, read_write] at ht
    split at ht
    · cases ht
    · exact h.2 v tag ht

theorem discover_values_bounded {n : Nat} (memory : EpochMemory n)
    {entries : List (Entry (Fin n))} (m : Move entries) (D : Nat)
    (h : memory.ValuesBounded entries.length D) (hd : memory.distance m.tail+1 ≤ D) :
    (memory.discover m).ValuesBounded entries.length D := by
  constructor
  · intro v
    simp only [EpochMemory.discover, EpochMemory.distance, read_write]
    split
    · exact hd
    · exact h.1 v
  · intro v tag ht
    simp only [EpochMemory.discover, read_write] at ht
    split at ht
    · have he : m.tag = tag := Option.some.inj ht
      rw [← he]
      exact m.index.isLt
    · exact h.2 v tag ht

theorem visit_move_values_bounded {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (held : List (Fin n)) (st : QueueState n) (m : Move entries)
    (D : Nat) (hi : QueueInvariant entries s held st)
    (hv : st.memory.ValuesBounded entries.length D) (hl : st.level+1 ≤ D)
    (ht : m.tail ∈ held) :
    (visitMove (entrySnapshot entries) m st).memory.ValuesBounded entries.length D := by
  rw [visit_move_spec]
  split
  · apply discover_values_bounded st.memory m D hv
    rw [hi.heldLevel m.tail ht]
    exact hl
  · exact hv

theorem scan_moves_values_bounded {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (held : List (Fin n)) (ms : List (Move entries)) (st : QueueState n)
    (D : Nat) (hi : QueueInvariant entries s held st)
    (hv : st.memory.ValuesBounded entries.length D) (hl : st.level+1 ≤ D)
    (ht : ∀ m ∈ ms, m.tail ∈ held) :
    (scanMoves (entrySnapshot entries) ms st).memory.ValuesBounded entries.length D := by
  induction ms generalizing st with
  | nil => exact hv
  | cons m ms ih =>
    have hm := ht m (by simp)
    have hn := visit_move_invariant entries s held st hi m hm
    have hb := visit_move_values_bounded entries s held st m D hi hv hl hm
    have hlevel : (visitMove (entrySnapshot entries) m st).level+1 ≤ D := by
      rw [(visit_move_shape m st).2]
      exact hl
    exact ih (visitMove (entrySnapshot entries) m st) hn hb hlevel
      (fun a ha => ht a (by simp [ha]))

theorem pop_queue_level_bound {n : Nat} (st next : QueueState n) (v : Fin n)
    (h : popQueue st = some (v,next)) : next.level ≤ st.level+1 := by
  cases hf : st.queue.front with
  | nil =>
    cases hb : st.queue.back.reverse with
    | nil => simp [popQueue,hf,hb] at h
    | cons u us =>
      simp only [popQueue,hf,hb,Option.some.injEq,Prod.mk.injEq] at h
      rw [← h.2]
      exact Nat.le_refl _
  | cons u us =>
    simp only [popQueue,hf,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.2]
    exact Nat.le_add_right _ _

theorem queue_round_level_bound {n : Nat} {entries : List (Entry (Fin n))}
    (table : Fin n → List (Move entries)) (st next : QueueState n)
    (hr : queueRound (entrySnapshot entries) table st = some next) :
    next.level ≤ st.level+1 := by
  cases hp : popQueue st with
  | none => simp [queueRound,hp] at hr
  | some p =>
    rcases p with ⟨u,held⟩
    simp only [queueRound,hp,Option.map_some,Option.some.injEq] at hr
    rw [← hr]
    change (scanMoves (entrySnapshot entries) (table u) held).level ≤ _
    rw [(scan_moves_shape (table u) held).2]
    exact pop_queue_level_bound st held u hp

theorem queue_round_values_bounded {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (table : Fin n → List (Move entries)) (htable : NeighborCorrect entries table)
    (st next : QueueState n) (D : Nat) (hi : QueueInvariant entries s [] st)
    (hv : st.memory.ValuesBounded entries.length D) (hl : st.level+2 ≤ D)
    (hr : queueRound (entrySnapshot entries) table st = some next) :
    next.memory.ValuesBounded entries.length D := by
  cases hp : popQueue st with
  | none => simp [queueRound,hp] at hr
  | some p =>
    rcases p with ⟨u,held⟩
    obtain ⟨hheld,hmem,_⟩ := pop_queue_invariant entries s st held u hi hp
    have hlev := pop_queue_level_bound st held u hp
    simp only [queueRound,hp,Option.map_some,Option.some.injEq] at hr
    rw [← hr]
    exact scan_moves_values_bounded entries s [u] (table u) held D hheld
      (by rw [hmem]; exact hv) (by omega)
      (by intro m hm; simp only [List.mem_singleton]; exact (htable m u).1 hm)

theorem queue_loop_values_bounded {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (table : Fin n → List (Move entries)) (htable : NeighborCorrect entries table)
    (fuel : Nat) (st : QueueState n) (D : Nat) (hi : QueueInvariant entries s [] st)
    (hv : st.memory.ValuesBounded entries.length D) (hl : st.level+fuel+1 ≤ D) :
    (queueLoop (entrySnapshot entries) table fuel st).memory.ValuesBounded entries.length D ∧
      (queueLoop (entrySnapshot entries) table fuel st).level ≤ st.level+fuel := by
  induction fuel generalizing st with
  | zero => exact ⟨hv,Nat.le_refl _⟩
  | succ fuel ih =>
    cases hr : queueRound (entrySnapshot entries) table st with
    | none => simp only [queueLoop,hr]; exact ⟨hv,by omega⟩
    | some next =>
      have hn := (queue_round_invariant entries s table htable st next hi hr).1
      have hlev := queue_round_level_bound table st next hr
      have hb := queue_round_values_bounded entries s table htable st next D hi hv (by omega) hr
      have hout := ih next hn hb (by omega)
      simp only [queueLoop,hr]
      exact ⟨hout.1,by omega⟩

theorem queue_search_values_bounded {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (table : Fin n → List (Move entries)) (memory : EpochMemory n)
    (htable : NeighborCorrect entries table) (hm : memory.Bounded)
    (hv : memory.ValuesBounded entries.length (n+1)) :
    (queueSearchByNeighbors entries s table memory).2.ValuesBounded entries.length (n+1) := by
  exact (queue_loop_values_bounded entries s table htable n (beginQueue memory s) (n+1)
    (begin_queue_invariant entries memory s hm)
    (begin_values_bounded memory s _ _ hv) (by simp [beginQueue])).1

theorem queue_machine_values_bounded {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (memory : QueueMachineMemory n) (hg : memory.Good entries)
    (hv : memory.cells.ValuesBounded entries.length (n+1)) :
    (runQueueMachine entries s memory).2.cells.ValuesBounded entries.length (n+1) := by
  apply queue_search_values_bounded entries s _ memory.cells
  · simp only [raw_neighbors_sized_eq]
    rw [hg.2.1]
    exact raw_neighbors_correct entries memory.topology hg.1
  · exact hg.2.2
  · exact hv

/-- Queue length bounds apply during a held-vertex adjacency scan as well as
between rounds. Reversing the back list cannot enlarge its representation. -/
theorem queue_storage_counts {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (held : List (Fin n)) (st : QueueState n) (h : QueueInvariant entries s held st) :
    st.done.length+held.length+st.queue.front.length+st.queue.back.length ≤ n := by
  have hs : st.covered held ⊆ List.finRange n := by intro v _; exact List.mem_finRange v
  have hc := h.distinct.length_le_of_subset hs
  simpa only [QueueState.covered,FIFO.contents,List.length_append,List.length_reverse,
    List.length_finRange,Nat.add_assoc] using hc

theorem raw_adjacency_tag_bound {n : Nat} (arcs : List (Arc (Fin n)))
    (v : Fin n) (tag : RecordTag) (h : tag ∈ readCell (rawAdjacency arcs) v) :
    tag.index < arcs.length := by
  rw [read_raw_adjacency] at h
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp h
  have hi := m.index.isLt
  simpa only [Move.tag,zeroFlow,List.length_map] using hi

theorem raw_adjacency_bucket_bound {n : Nat} (arcs : List (Arc (Fin n))) (v : Fin n) :
    (readCell (rawAdjacency arcs) v).length ≤ 2*arcs.length := by
  rw [read_raw_adjacency,List.length_map,build_adjacency_bucket]
  have h := List.length_filter_le (fun m : Move (zeroFlow arcs) => decide (m.tail=v))
    (allMoves (zeroFlow arcs))
  simpa only [List.length_reverse,all_moves_length,zeroFlow,List.length_map] using h

/-- Prefixes of the actual FIFO round function, starting from the fresh epoch. -/
inductive QueueRoundPrefix {n : Nat} (entries : List (Entry (Fin n)))
    (table : Fin n → List (Move entries)) (memory : EpochMemory n) (s : Fin n) :
    Nat → QueueState n → Prop
  | initial : QueueRoundPrefix entries table memory s 0 (beginQueue memory s)
  | advance {k : Nat} {st next : QueueState n}
      (prior : QueueRoundPrefix entries table memory s k st)
      (round : queueRound (entrySnapshot entries) table st = some next) :
      QueueRoundPrefix entries table memory s (k+1) next

theorem queue_round_prefix_bounds {n : Nat} (entries : List (Entry (Fin n)))
    (table : Fin n → List (Move entries)) (memory : EpochMemory n) (s : Fin n)
    (htable : NeighborCorrect entries table) (hm : memory.Bounded)
    (hv : memory.ValuesBounded entries.length (n+1)) (k : Nat) (st : QueueState n)
    (h : QueueRoundPrefix entries table memory s k st) :
    QueueInvariant entries s [] st ∧ st.done.length=k ∧ st.level ≤ k ∧
      st.memory.ValuesBounded entries.length (n+1) ∧ st.memory.epoch=memory.epoch+1 ∧ k ≤ n := by
  induction h with
  | initial =>
    exact ⟨begin_queue_invariant entries memory s hm,rfl,Nat.le_refl _,
      begin_values_bounded memory s _ _ hv,rfl,Nat.zero_le _⟩
  | @advance k st next prior hr ih =>
    have hnext := queue_round_invariant entries s table htable st next ih.1 hr
    have hcounts := queue_distinct_count entries s next hnext.1
    have hk : k+1 ≤ n := by omega
    have hlev := queue_round_level_bound table st next hr
    have hvals := queue_round_values_bounded entries s table htable st next (n+1)
      ih.1 ih.2.2.2.1 (by omega) hr
    exact ⟨hnext.1,by omega,by omega,hvals,
      (queue_round_epoch _ _ _ _ hr).trans ih.2.2.2.2.1,hk⟩

/-- This covers every intermediate adjacency scan, including partial scans.
The caller may supply any prefix of the popped vertex's actual cached bucket. -/
theorem queue_prefix_scan_bounds {n : Nat} (entries : List (Entry (Fin n)))
    (table : Fin n → List (Move entries)) (memory : EpochMemory n) (s : Fin n)
    (htable : NeighborCorrect entries table) (hm : memory.Bounded)
    (hv : memory.ValuesBounded entries.length (n+1)) (k : Nat) (st held : QueueState n)
    (u : Fin n) (hprefix : QueueRoundPrefix entries table memory s k st)
    (hpop : popQueue st = some (u,held)) (ms : List (Move entries))
    (hms : ∀ m ∈ ms, m.tail=u) :
    let scanned := scanMoves (entrySnapshot entries) ms held
    QueueInvariant entries s [u] scanned ∧
      scanned.memory.ValuesBounded entries.length (n+1) ∧
      scanned.level ≤ n ∧ scanned.memory.epoch=memory.epoch+1 ∧
      scanned.done.length+1+scanned.queue.front.length+scanned.queue.back.length ≤ n := by
  have hi := queue_round_prefix_bounds entries table memory s htable hm hv k st hprefix
  obtain ⟨hheld,hmem,hdone⟩ := pop_queue_invariant entries s st held u hi.1 hpop
  have hc := queue_storage_counts entries s [u] held hheld
  have hdk : held.done.length=k := (congrArg List.length hdone).trans hi.2.1
  have hk : k+1 ≤ n := by simp only [List.length_singleton] at hc; omega
  have hlev := pop_queue_level_bound st held u hpop
  have htails : ∀ m ∈ ms, m.tail ∈ [u] := by intro m h; simp [hms m h]
  have hscan := (scan_moves_invariant_settled entries s [u] ms held hheld htails).1
  have hvals := scan_moves_values_bounded entries s [u] ms held (n+1) hheld
    (by rw [hmem]; exact hi.2.2.2.1) (by omega) htails
  refine ⟨hscan,hvals,?_,?_,?_⟩
  · rw [(scan_moves_shape ms held).2]
    omega
  · rw [scan_moves_epoch,show held.memory.epoch=st.memory.epoch by rw [hmem]]
    exact hi.2.2.2.2.1
  · simpa only [List.length_singleton] using queue_storage_counts entries s [u] _ hscan

theorem queue_partial_scan_bounds {n : Nat} (entries : List (Entry (Fin n)))
    (table : Fin n → List (Move entries)) (memory : EpochMemory n) (s : Fin n)
    (htable : NeighborCorrect entries table) (hm : memory.Bounded)
    (hv : memory.ValuesBounded entries.length (n+1)) (k : Nat) (st held : QueueState n)
    (u : Fin n) (hprefix : QueueRoundPrefix entries table memory s k st)
    (hpop : popQueue st = some (u,held)) (p : Nat) :
    let scanned := scanMoves (entrySnapshot entries) ((table u).take p) held
    scanned.memory.ValuesBounded entries.length (n+1) ∧ scanned.level ≤ n ∧
      ∀ v, readCell scanned.memory.marks v ≤ memory.epoch+1 := by
  have hs := queue_prefix_scan_bounds entries table memory s htable hm hv k st held u
    hprefix hpop ((table u).take p) (by
      intro m h
      exact (htable m u).1 (List.mem_of_mem_take h))
  refine ⟨hs.2.1,hs.2.2.1,?_⟩
  intro v
  have hvb := hs.1.memory.bounded v
  rw [hs.2.2.2.1] at hvb
  exact hvb

theorem augmenting_run_append {n : Nat} (s t : Fin n)
    (entries middle result : List (Entry (Fin n))) (k l : Nat)
    (h₁ : AugmentingRun s t entries k middle) (h₂ : AugmentingRun s t middle l result) :
    AugmentingRun s t entries (k+l) result := by
  induction h₁ with
  | refl => simpa using h₂
  | step path hp hlen hpos hup htrace _ ih =>
    simpa only [Nat.add_assoc,Nat.add_comm 1 l] using
      AugmentingRun.step path hp hlen hpos hup htrace (ih h₂)

/-- The prefix relation records only actual accepted calls and updates of the
concrete executable solver. It carries no correctness or boundedness premise. -/
inductive QueueFlowPrefix {n : Nat} (arcs : List (Arc (Fin n))) (s t : Fin n) :
    Nat → List (Entry (Fin n)) → QueueMachineMemory n → Prop
  | initial : QueueFlowPrefix arcs s t 0 (zeroFlow arcs) (QueueMachineMemory.initial arcs)
  | advance {k : Nat} {entries result : List (Entry (Fin n))}
      {memory : QueueMachineMemory n} (path : List (Move entries))
      (prior : QueueFlowPrefix arcs s t k entries memory)
      (reached : (runQueueMachine entries s memory).1.reached t = true)
      (extracted : fastPredecessorPath (runQueueMachine entries s memory).1 s t = some path)
      (updated : fastAugmentPath path (fastBottleneck path) = some result) :
      QueueFlowPrefix arcs s t (k+1) result (runQueueMachine entries s memory).2

theorem queue_flow_prefix_invariant {n : Nat} (arcs : List (Arc (Fin n))) (s t : Fin n)
    (k : Nat) (entries : List (Entry (Fin n))) (memory : QueueMachineMemory n)
    (h : QueueFlowPrefix arcs s t k entries memory) :
    memory.Good entries ∧ memory.cells.ValuesBounded entries.length (n+1) ∧
      memory.cells.epoch = k ∧ AugmentingRun s t (zeroFlow arcs) k entries := by
  induction h with
  | initial =>
    exact ⟨(queueSearchMachine n).initial_good arcs, initial_values_bounded _ _ _, rfl, .refl _⟩
  | @advance k entries result memory path prior hr hp hu ih =>
    have hc := (queue_machine_run_correct entries s memory ih.1).1
    obtain ⟨path',result',hpath,hvalid,hlen,hpos,hupdate,htrace⟩ :=
      predecessor_augmentation_exists entries s t _ hc hr
    have hpe : path'=path := by
      rw [fast_predecessor_path_eq] at hp
      exact Option.some.inj (hpath.symm.trans hp)
    subst path'
    have hue : result'=result := by
      rw [fast_augment_path_eq,fast_bottleneck_eq] at hu
      exact Option.some.inj (hupdate.symm.trans hu)
    subst result'
    have hn := augment_trace_network _ _ _ _ _ (tight_trace_augmentation _ _ _ _ _ _ htrace)
    have hl := network_equal_lengths entries result hn
    have hgood := (queue_machine_run_correct entries s memory ih.1).2
    have hvalues := queue_machine_values_bounded entries s memory ih.1 ih.2.1
    refine ⟨(queueSearchMachine n).network_transport entries result _ hn hgood, ?_, ?_, ?_⟩
    · rw [hl]
      exact hvalues
    · rw [queue_machine_epoch,ih.2.2.1]
    · exact augmenting_run_append s t _ _ _ k 1 ih.2.2.2
        (.step path hvalid hlen hpos hupdate htrace (.refl _))

theorem queue_flow_prefix_support_bound {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) (k : Nat) (entries : List (Entry (Fin n)))
    (memory : QueueMachineMemory n) (h : QueueFlowPrefix arcs s t k entries memory) :
    k ≤ augmentationBudget n arcs.length := by
  have hi := queue_flow_prefix_invariant arcs s t k entries memory h
  have hk := augmenting_run_support_bound s t hst _ _ _ hi.2.2.2
  simpa only [augmentationBudget,zeroFlow,List.length_map] using hk

/-- All raw cells before and after every concrete search are bounded, including
unseen/stale cells retained from every earlier epoch. -/
theorem queue_flow_prefix_raw_bounds {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) (k : Nat) (entries : List (Entry (Fin n)))
    (memory : QueueMachineMemory n) (h : QueueFlowPrefix arcs s t k entries memory) :
    memory.cells.ValuesBounded arcs.length (n+1) ∧
      (runQueueMachine entries s memory).2.cells.ValuesBounded arcs.length (n+1) ∧
      memory.cells.epoch ≤ augmentationBudget n arcs.length ∧
      (runQueueMachine entries s memory).2.cells.epoch ≤ augmentationBudget n arcs.length+1 ∧
      ∀ v, readCell memory.cells.marks v ≤ augmentationBudget n arcs.length ∧
        readCell (runQueueMachine entries s memory).2.cells.marks v ≤
          augmentationBudget n arcs.length+1 := by
  have hi := queue_flow_prefix_invariant arcs s t k entries memory h
  have hk := queue_flow_prefix_support_bound arcs s t hst k entries memory h
  have hn := augmenting_run_network s t _ _ _ hi.2.2.2
  have hlen : entries.length = arcs.length := by
    have hh := congrArg List.length hn
    simpa [network,zeroFlow] using hh
  have hnext := queue_machine_values_bounded entries s memory hi.1 hi.2.1
  have hgoodnext := (queue_machine_run_correct entries s memory hi.1).2
  rw [hlen] at hnext
  refine ⟨by simpa only [hlen] using hi.2.1,hnext,by omega,?_,?_⟩
  · rw [queue_machine_epoch,hi.2.2.1]
    omega
  · intro v
    have hb := hi.1.2.2 v
    have hbn := hgoodnext.2.2 v
    rw [queue_machine_epoch] at hbn
    omega

/-- The actual recursive executable cannot leave the proved prefix relation. -/
theorem flow_loop_returns_prefix {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (fuel k : Nat) (entries : List (Entry (Fin n)))
    (memory : QueueMachineMemory n) (hprefix : QueueFlowPrefix arcs s t k entries memory)
    (out : SolverOutput (queueSearchMachine n))
    (hout : flowLoop (queueSearchMachine n) s t fuel entries memory = some out) :
    ∃ (l : Nat) (before : QueueMachineMemory n),
      QueueFlowPrefix arcs s t l out.entries before ∧
        out.memory = (runQueueMachine out.entries s before).2 := by
  induction fuel generalizing k entries memory out with
  | zero =>
    by_cases hr : (runQueueMachine entries s memory).1.reached t = true
    · simp [flowLoop,queueSearchMachine,hr] at hout
    · have ho : (⟨entries,(runQueueMachine entries s memory).1.reached,
          (runQueueMachine entries s memory).2⟩ : SolverOutput (queueSearchMachine n))=out := by
        apply Option.some.inj
        simpa only [flowLoop,queueSearchMachine,hr,Bool.false_eq_true,ite_false] using hout
      subst out
      exact ⟨k,memory,hprefix,rfl⟩
  | succ fuel ih =>
    by_cases hr : (runQueueMachine entries s memory).1.reached t = true
    · cases hp : fastPredecessorPath (runQueueMachine entries s memory).1 s t with
      | none =>
        simp only [flowLoop,queueSearchMachine,hr,ite_true,hp] at hout
        cases hout
      | some path =>
        cases hu : fastAugmentPath path (fastBottleneck path) with
        | none =>
          simp only [flowLoop,queueSearchMachine,hr,ite_true,hp,hu] at hout
          cases hout
        | some middle =>
          have hrec : flowLoop (queueSearchMachine n) s t fuel middle
              (runQueueMachine entries s memory).2 = some out := by
            simpa only [flowLoop,queueSearchMachine,hr,ite_true,hp,hu] using hout
          exact ih (k+1) middle _ (.advance path hprefix hr hp hu) out hrec
    · have ho : (⟨entries,(runQueueMachine entries s memory).1.reached,
          (runQueueMachine entries s memory).2⟩ : SolverOutput (queueSearchMachine n))=out := by
        apply Option.some.inj
        simpa only [flowLoop,queueSearchMachine,hr,Bool.false_eq_true,ite_false] using hout
      subst out
      exact ⟨k,memory,hprefix,rfl⟩

theorem edmonds_karp_raw_memory_bounds {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) (out : SolverOutput (queueSearchMachine n))
    (hout : edmondsKarp arcs s t = some out) :
    out.memory.cells.ValuesBounded arcs.length (n+1) ∧
      out.memory.cells.epoch ≤ augmentationBudget n arcs.length+1 ∧
      ∀ v, readCell out.memory.cells.marks v ≤ augmentationBudget n arcs.length+1 := by
  obtain ⟨l,before,hprefix,houtmem⟩ := flow_loop_returns_prefix arcs s t _ 0 _ _
    QueueFlowPrefix.initial out hout
  have hb := queue_flow_prefix_raw_bounds arcs s t hst l out.entries before hprefix
  rw [houtmem]
  exact ⟨hb.2.1,hb.2.2.2.1,fun v => (hb.2.2.2.2 v).2⟩

theorem edmonds_karp_raw_memory_bits {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) (out : SolverOutput (queueSearchMachine n))
    (hout : edmondsKarp arcs s t = some out) (v : Fin n) :
    (out.memory.cells.distance v).log2+1 ≤ (n+1).log2+1 ∧
      (readCell out.memory.cells.marks v).log2+1 ≤
        (augmentationBudget n arcs.length+1).log2+1 ∧
      ∀ tag, readCell out.memory.cells.predecessors v=some tag →
        tag.index.log2+1 ≤ arcs.length.log2+1 := by
  have hb := edmonds_karp_raw_memory_bounds arcs s t hst out hout
  refine ⟨runtime_nat_bit_bound _ _ (hb.1.1 v),runtime_nat_bit_bound _ _ (hb.2.2 v),?_⟩
  intro tag ht
  exact runtime_nat_bit_bound _ _ (Nat.le_of_lt (hb.1.2 v tag ht))

/-- The initial sentinel C+1 and every partial suffix minimum in the real
array bottleneck scan have this bound, including its empty suffix. -/
theorem array_bottleneck_intermediate_bound {entries : List (Entry V)}
    (records : Array (Entry V)) (base : Nat) (path : List (Move entries)) :
    (arrayBottleneckCounted records base path).1 ≤ base := by
  induction path with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    simp only [arrayBottleneckCounted]
    split
    · exact Nat.zero_le _
    · exact Nat.le_trans (Nat.min_le_right _ _) ih

theorem actual_bottleneck_scan_bits {entries : List (Entry V)}
    (path : List (Move entries)) (p : Nat) :
    ((arrayBottleneckCounted entries.toArray (capacitySum (network entries)+1)
      (path.drop p)).1).log2+1 ≤ (capacitySum (network entries)+1).log2+1 :=
  runtime_nat_bit_bound _ _ (array_bottleneck_intermediate_bound _ _ _)

/-- Array updates preserve the fixed arc capacities even at partial path
prefixes, so the same capacity-sum bounds apply before every later push. -/
theorem array_augment_at_network (records result : Array (Entry V)) (i : Nat)
    (backward : Bool) (delta : Nat)
    (h : arrayAugmentAt records i backward delta=some result) :
    network result.toList=network records.toList := by
  have hr := array_augment_at_refines records i backward delta
  rw [h] at hr
  exact augment_at_network _ _ _ _ _ hr.symm

theorem array_push_intermediate_bound (records : Array (Entry V)) (arcs : List (Arc V))
    (hnet : network records.toList=arcs) (e : Entry V) (he : e ∈ records.toList)
    (delta : Nat) (hd : delta ≤ capacitySum arcs) :
    e.amount+delta ≤ 2*capacitySum arcs ∧ e.amount-delta ≤ capacitySum arcs ∧
      e.arc.capacity-e.amount ≤ capacitySum arcs := by
  have ha := flow_amount_le_total records.toList e he
  have hr := residual_capacity_le_total records.toList (forwardResidual e)
    (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
  rw [hnet] at ha hr
  simp only [forwardResidual] at hr
  omega

end Flow
end Paper2
