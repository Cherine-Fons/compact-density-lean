import Paper2.FlowQueueMachine

/-! Counted cached FIFO execution. Every original record orientation is scanned
at most once, and queue transfer work is charged against enqueue credits. -/

namespace Paper2
namespace Flow

/-- The two orientations of each original record are enumerated once. -/
theorem all_moves_nodup (entries : List (Entry V)) : (allMoves entries).Nodup := by
  unfold allMoves
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    simp
  · apply (List.nodup_finRange entries.length).imp
    intro i j hij a ha b hb hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    all_goals
      have heq := congrArg Move.index hab
      exact hij heq

/-- Bucket order is the reversal of the unique enumerated orientations for its
tail; this proves multiplicity and count, beyond mere set membership. -/
theorem cache_moves_bucket {n : Nat} {entries : List (Entry (Fin n))}
    (ms : List (Move entries)) (table : Adjacency entries) (v : Fin n) :
    readCell (cacheMoves (entrySnapshot entries) ms table) v =
      (ms.filter (fun m => decide (m.tail = v))).reverse ++ readCell table v := by
  induction ms generalizing table with
  | nil => simp [cacheMoves]
  | cons m ms ih =>
    rw [cacheMoves, ih]
    simp only [cacheOne, snapshot_tail_eq, read_write]
    by_cases h : m.tail = v
    · simp [h, List.append_assoc]
    · simp [h, Ne.symm h]

theorem build_adjacency_bucket {n : Nat} (entries : List (Entry (Fin n))) (v : Fin n) :
    readCell (buildAdjacency entries) v =
      ((allMoves entries).filter (fun m => decide (m.tail = v))).reverse := by
  rw [buildAdjacency, cache_moves_bucket]
  simp [readCell]

theorem build_adjacency_nodup {n : Nat} (entries : List (Entry (Fin n))) (v : Fin n) :
    (readCell (buildAdjacency entries) v).Nodup := by
  rw [build_adjacency_bucket]
  apply List.pairwise_reverse.mpr
  exact ((all_moves_nodup entries).filter _).imp (fun h => Ne.symm h)

theorem move_tag_injective {entries : List (Entry V)} (a b : Move entries)
    (h : a.tag = b.tag) : a = b := by
  have hi := congrArg RecordTag.index h
  have hb := congrArg RecordTag.backward h
  have hidx : a.index = b.index := Fin.ext hi
  cases a; cases b
  cases hidx
  cases hb
  rfl

theorem raw_adjacency_nodup {n : Nat} (arcs : List (Arc (Fin n))) (v : Fin n) :
    (readCell (rawAdjacency arcs) v).Nodup := by
  rw [read_raw_adjacency]
  apply List.Pairwise.map (R := fun (a b : Move (zeroFlow arcs)) => a ≠ b) Move.tag
    (fun a b hab htag => hab (move_tag_injective a b htag))
  exact build_adjacency_nodup (zeroFlow arcs) v

theorem raw_neighbors_nodup {n : Nat} (entries : List (Entry (Fin n)))
    (arcs : List (Arc (Fin n))) (v : Fin n) :
    (rawNeighbors entries (rawAdjacency arcs) v).Nodup := by
  unfold rawNeighbors
  apply List.Pairwise.filterMap (R := fun (a b : RecordTag) => a ≠ b) (decodeMove entries)
  · intro a b hab x hx y hy hxy
    have hxa := (decode_move_eq_some_iff a x).1 hx
    have hyb := (decode_move_eq_some_iff b y).1 hy
    subst y
    exact hab (hxa.symm.trans hyb)
  · exact raw_adjacency_nodup arcs v

/-- Scanning distinct vertex buckets cannot repeat an indexed orientation. -/
theorem neighbor_scan_nodup {n : Nat} (entries : List (Entry (Fin n)))
    (table : Fin n → List (Move entries)) (hcorrect : NeighborCorrect entries table)
    (hbucket : ∀ v, (table v).Nodup) (vertices : List (Fin n)) (hvertices : vertices.Nodup) :
    (vertices.flatMap table).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun v _ => hbucket v, ?_⟩
  apply hvertices.imp
  intro u v huv a ha b hb hab
  have hta := (hcorrect a u).1 ha
  have htb := (hcorrect b v).1 hb
  subst b
  exact huv (hta.symm.trans htb)

/-- Exact support-only bound for all cached lists scanned at distinct tails. -/
theorem neighbor_scan_count {n : Nat} (entries : List (Entry (Fin n)))
    (table : Fin n → List (Move entries)) (hcorrect : NeighborCorrect entries table)
    (hbucket : ∀ v, (table v).Nodup) (vertices : List (Fin n)) (hvertices : vertices.Nodup) :
    (vertices.flatMap table).length ≤ 2 * entries.length := by
  have hn := neighbor_scan_nodup entries table hcorrect hbucket vertices hvertices
  have hs : vertices.flatMap table ⊆ allMoves entries := by
    intro m _; exact mem_all_moves entries m
  have hl := hn.length_le_of_subset hs
  simpa only [all_moves_length] using hl


/-- Saved RAM credits pay for each dequeue and each eventual back-stack reversal. -/
def queueCredit (st : QueueState n) : Nat :=
  40 * st.queue.contents.length + 2 * st.queue.back.length

/-- Conservative primitive-RAM charge for exactly the branch executed by a scan:
indexed residual reads/tests plus, when discovered, three cell writes and enqueue.
The allowance also covers decoding that fixed cached record tag. -/
def visitRAMCharge {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) (m : Move entries) (st : QueueState n) : Nat :=
  if 0 < snapshotCapacity records m ∧ st.memory.seen (snapshotHead records m) = false then 30 else 12

def scanRAMCharge {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) :
    List (Move entries) → QueueState n → Nat
  | [], _ => 0
  | m :: ms, st => visitRAMCharge records m st +
      scanRAMCharge records ms (visitMove records m st)

theorem visit_ram_charge_bound {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) (m : Move entries) (st : QueueState n) :
    visitRAMCharge records m st ≤ 30 := by
  unfold visitRAMCharge
  split <;> omega

theorem discover_queue_credit {n : Nat} {entries : List (Entry (Fin n))}
    (m : Move entries) (st : QueueState n) : queueCredit (st.discover m) = queueCredit st + 42 := by
  simp [queueCredit, QueueState.discover, FIFO.enqueue, FIFO.contents, List.length_append,
    Nat.mul_add]
  omega

theorem visit_queue_credit {n : Nat} {entries : List (Entry (Fin n))}
    (m : Move entries) (st : QueueState n) :
    queueCredit (visitMove (entrySnapshot entries) m st) ≤ queueCredit st + 42 := by
  rw [visit_move_spec]
  split
  · rw [discover_queue_credit]; exact Nat.le_refl _
  · omega

/-- Scan work plus credits for every newly enqueued vertex is linear in the
actual cached adjacency list, including entries whose residual capacity is zero. -/
theorem scan_ram_amortized {n : Nat} {entries : List (Entry (Fin n))}
    (ms : List (Move entries)) (st : QueueState n) :
    scanRAMCharge (entrySnapshot entries) ms st +
      queueCredit (scanMoves (entrySnapshot entries) ms st) ≤ queueCredit st + 72 * ms.length := by
  induction ms generalizing st with
  | nil => simp [scanRAMCharge, scanMoves]
  | cons m ms ih =>
    have hc := visit_ram_charge_bound (entrySnapshot entries) m st
    have hq := visit_queue_credit m st
    have ht := ih (visitMove (entrySnapshot entries) m st)
    simp only [scanRAMCharge, scanMoves, List.length_cons]
    omega

/-- Actual transfer and dequeue work is paid by the popped queue's credits. -/
theorem pop_queue_credit {n : Nat} (st next : QueueState n) (u : Fin n)
    (h : popQueue st = some (u, next)) :
    40 + 2 * st.queue.transferCost + queueCredit next ≤ queueCredit st := by
  cases hf : st.queue.front with
  | cons a as =>
    simp only [popQueue, hf, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [queueCredit, FIFO.contents, FIFO.transferCost, hf, Nat.mul_add]
    omega
  | nil =>
    cases hr : st.queue.back.reverse with
    | nil => simp [popQueue, hf, hr] at h
    | cons a as =>
      simp only [popQueue, hf, hr, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hl : st.queue.back.length = as.length + 1 := by
        have hx := congrArg List.length hr
        simpa using hx
      simp [queueCredit, FIFO.contents, FIFO.transferCost, hf, hl, Nat.mul_add]
      omega

def scanVolume {n : Nat} {entries : List (Entry (Fin n))}
    (table : Fin n → List (Move entries)) (st : QueueState n) : Nat :=
  (st.done.flatMap table).length

/-- Charge follows the actual queue branch and recursively the exact next state;
40 also covers constant loop, bucket-access and end-of-search checks. -/
def queueRAMCharge {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) (table : Fin n → List (Move entries)) :
    Nat → QueueState n → Nat
  | 0, _ => 40
  | fuel+1, st => match popQueue st with
    | none => 40
    | some (u, held) =>
        40 + 2 * st.queue.transferCost + scanRAMCharge records (table u) held +
          queueRAMCharge records table fuel (finishVertex (scanMoves records (table u) held) u)

/-- The full actual loop's RAM charge is bounded by its scanned record volume;
no term proportional to all N vertices is charged per search. -/
theorem queue_ram_amortized {n : Nat} (entries : List (Entry (Fin n)))
    (table : Fin n → List (Move entries)) (fuel : Nat) (st : QueueState n) :
    queueRAMCharge (entrySnapshot entries) table fuel st +
      queueCredit (queueLoop (entrySnapshot entries) table fuel st) + 72 * scanVolume table st ≤
      40 + queueCredit st + 72 * scanVolume table (queueLoop (entrySnapshot entries) table fuel st) := by
  induction fuel generalizing st with
  | zero => simp [queueRAMCharge, queueLoop]
  | succ fuel ih =>
    cases hp : popQueue st with
    | none => simp [queueRAMCharge, queueLoop, queueRound, hp]
    | some pair =>
      obtain ⟨u, held⟩ := pair
      let scanned := scanMoves (entrySnapshot entries) (table u) held
      let next := finishVertex scanned u
      have hpop := pop_queue_credit st held u hp
      have hscan := scan_ram_amortized (table u) held
      have hrest := ih next
      have hdone : held.done = st.done := by
        cases hf : st.queue.front with
        | cons a as =>
          simp only [popQueue, hf, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩
          rfl
        | nil =>
          cases hr : st.queue.back.reverse with
          | nil => simp [popQueue, hf, hr] at hp
          | cons a as =>
            simp only [popQueue, hf, hr, Option.some.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, rfl⟩
            rfl
      have hvol : scanVolume table next = (table u).length + scanVolume table st := by
        have hs := (scan_moves_shape (table u) held).1
        simp only [next, finishVertex, scanVolume, List.flatMap_cons, List.length_append]
        change (table u).length + (scanned.done.flatMap table).length = _
        rw [hs, hdone]
      have hcredit : queueCredit next = queueCredit scanned := rfl
      simp only [queueRAMCharge, queueLoop, queueRound, hp, Option.map_some]
      change 40 + 2 * st.queue.transferCost + scanRAMCharge (entrySnapshot entries) (table u) held +
        queueRAMCharge (entrySnapshot entries) table fuel next +
        queueCredit (queueLoop (entrySnapshot entries) table fuel next) + 72 * scanVolume table st ≤ _
      rw [hvol] at hrest
      change scanRAMCharge (entrySnapshot entries) (table u) held + queueCredit scanned ≤
        queueCredit held + 72 * (table u).length at hscan
      rw [hcredit] at hrest
      dsimp only [next, scanned] at *
      omega


/-- Every valid raw cache tag decodes once, so the per-bucket decoding work is
exactly the number of record scans charged by the loop. -/
theorem raw_neighbors_length {n : Nat} (entries : List (Entry (Fin n)))
    (arcs : List (Arc (Fin n))) (hnet : network entries = arcs) (v : Fin n) :
    (rawNeighbors entries (rawAdjacency arcs) v).length = (readCell (rawAdjacency arcs) v).length := by
  have hvalid : ∀ tag ∈ readCell (rawAdjacency arcs) v, ∃ m, decodeMove entries tag = some m := by
    intro tag ht
    rw [read_raw_adjacency] at ht
    obtain ⟨a, _, htag⟩ := List.mem_map.mp ht
    subst tag
    have hn : network entries = network (zeroFlow arcs) := by simpa using hnet
    obtain ⟨m, hm⟩ := same_network_has_tag (zeroFlow arcs) entries hn a
    exact ⟨m, (decode_move_eq_some_iff a.tag m).2 hm⟩
  have hfull : ∀ tags : List RecordTag,
      (∀ tag ∈ tags, ∃ m, decodeMove entries tag = some m) →
      (tags.filterMap (decodeMove entries)).length = tags.length := by
    intro tags hall
    induction tags with
    | nil => rfl
    | cons tag tags ih =>
      obtain ⟨m, hm⟩ := hall tag (by simp)
      have ht := ih (fun a ha => hall a (by simp [ha]))
      simp [hm, ht]
  exact hfull _ hvalid

theorem queue_search_ram_bound {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (table : Fin n → List (Move entries)) (memory : EpochMemory n)
    (htable : NeighborCorrect entries table) (hbucket : ∀ v, (table v).Nodup)
    (hmem : memory.Bounded) :
    queueRAMCharge (entrySnapshot entries) table n (beginQueue memory s) ≤
      144 * entries.length + 80 := by
  obtain ⟨hi, hempty⟩ := queue_loop_complete entries s table htable n (beginQueue memory s)
    (begin_queue_invariant entries memory s hmem) (by simp [beginQueue])
  let result := queueLoop (entrySnapshot entries) table n (beginQueue memory s)
  have hnd : result.done.Nodup := by
    have hd := hi.distinct
    simpa only [QueueState.covered, List.append_nil, hempty] using hd
  have hscan := neighbor_scan_count entries table htable hbucket result.done hnd
  have ham := queue_ram_amortized entries table n (beginQueue memory s)
  have hcredit : queueCredit (beginQueue memory s) = 40 := by
    simp [queueCredit, beginQueue, FIFO.contents]
  have hvol : scanVolume table (beginQueue memory s) = 0 := rfl
  rw [hcredit, hvol] at ham
  change scanVolume table result ≤ 2 * entries.length at hscan
  dsimp only [result] at hscan
  omega

/-- Search charge in the explicit RAM model: one O(E) snapshot/length pass,
fresh-epoch source writes, lazy cached-tag decoding, scans and FIFO transfers.
No fresh N-cell allocation occurs in runQueueMachine. -/
def queueSearchCharge {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (memory : QueueMachineMemory n) : Nat :=
  let edgeCount := entries.length
  let table := rawNeighborsSized entries edgeCount rfl memory.adjacency
  6 * edgeCount + 20 +
    queueRAMCharge (entrySnapshot entries) table n (beginQueue memory.cells s)

/-- The concrete persistent FIFO implementation costs O(E+1) RAM operations per
search, including the empty network. The constant is an explicit conservative
primitive-operation charge, independent of capacities and isolated vertices. -/
theorem queue_machine_linear_charge {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (memory : QueueMachineMemory n) (h : memory.Good entries) :
    queueSearchCharge entries s memory ≤ 200 * (entries.length + 1) := by
  have hc : NeighborCorrect entries (rawNeighbors entries memory.adjacency) := by
    rw [h.2.1]
    exact raw_neighbors_correct entries memory.topology h.1
  have hn : ∀ v, (rawNeighbors entries memory.adjacency v).Nodup := by
    intro v
    rw [h.2.1]
    exact raw_neighbors_nodup entries memory.topology v
  have hb := queue_search_ram_bound entries s (rawNeighbors entries memory.adjacency)
    memory.cells hc hn h.2.2
  unfold queueSearchCharge
  simp only [raw_neighbors_sized_eq]
  omega

/-- All vertex buckets together hold exactly 2E indexed residual orientations. -/
theorem adjacency_total_records {n : Nat} (entries : List (Entry (Fin n))) :
    ((List.finRange n).flatMap (readCell (buildAdjacency entries))).length = 2 * entries.length := by
  have hc : NeighborCorrect entries (readCell (buildAdjacency entries)) :=
    build_adjacency_exact entries
  have hu := neighbor_scan_count entries _ hc (build_adjacency_nodup entries)
    (List.finRange n) (List.nodup_finRange n)
  have hs : allMoves entries ⊆ (List.finRange n).flatMap (readCell (buildAdjacency entries)) := by
    intro m _
    apply List.mem_flatMap.mpr
    exact ⟨m.tail, List.mem_finRange m.tail, (build_adjacency_exact entries m m.tail).2 rfl⟩
  have hl := (all_moves_nodup entries).length_le_of_subset hs
  rw [all_moves_length] at hl
  omega

theorem raw_adjacency_total_records {n : Nat} (arcs : List (Arc (Fin n))) :
    ((List.finRange n).flatMap (readCell (rawAdjacency arcs))).length = 2 * arcs.length := by
  have heq : ∀ vs : List (Fin n),
      (vs.flatMap (readCell (rawAdjacency arcs))).length =
        (vs.flatMap (readCell (buildAdjacency (zeroFlow arcs)))).length := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.length_append, read_raw_adjacency, List.length_map, ih]
  rw [heq, adjacency_total_records]
  simp [zeroFlow]

/-- One-time construction charge counts actual bucket records plus vertex-array
initialization, source-record conversion and fixed indexed orientation insertion. -/
def queueInitializationCharge {n : Nat} (arcs : List (Arc (Fin n))) : Nat :=
  10 * n + 10 * (allMoves (zeroFlow arcs)).length +
    10 * ((List.finRange n).flatMap (readCell (rawAdjacency arcs))).length + 10 * arcs.length + 20

theorem queue_initialization_linear_charge {n : Nat} (arcs : List (Arc (Fin n))) :
    queueInitializationCharge arcs ≤ 200 * (n + arcs.length + 1) := by
  unfold queueInitializationCharge
  rw [all_moves_length, raw_adjacency_total_records]
  have hz : (zeroFlow arcs).length = arcs.length := by simp [zeroFlow]
  rw [hz]
  omega

end Flow
end Paper2
