import Paper2.FlowSearchResult
import Paper2.FlowShortestAugmentation

/-!
Executable backwards predecessor extraction with a forward-list accumulator.
No repeated append or graph search is hidden in path reconstruction.

The counted model uses indexed predecessor and arc tables: a source comparison
and its branch cost two; a nonsource fuel inspection costs one; predecessor read
and option branch cost two; the successful continuation charges three for the
indexed/oriented endpoint read, one output cell and one fuel decrement. Thus a
successful predecessor link costs ten and the source exit costs two. Register
bookkeeping and erased proofs are free. These are abstract RAM charges, not Lean
list-indexing/evaluator costs. SearchCorrect must be supplied by an actual search
implementation; no search oracle is assumed in the executable data structure.
-/

namespace Paper2
namespace Flow

def extractBack {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s : Fin n) :
    Nat → Fin n → List (Move entries) → Option (List (Move entries)) × Nat
  | fuel, v, suffix =>
      if v = s then (some suffix, 2) else
        match fuel with
        | 0 => (none, 3)
        | k+1 =>
            match r.predecessor v with
            | none => (none, 5)
            | some m =>
                let rest := extractBack r s k m.tail (m :: suffix)
                (rest.1, 10 + rest.2)

def predecessorPath {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s t : Fin n) : Option (List (Move entries)) :=
  (extractBack r s n t []).1

private theorem extract_back_correct {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s : Fin n) (hc : SearchCorrect entries s r)
    (fuel : Nat) (v t : Fin n) (suffix : List (Move entries))
    (hr : r.reached v = true) (hf : r.distance v ≤ fuel)
    (hp : IndexedPath entries v suffix t) (htight : TightIndexedPath r.distance suffix) :
    ∃ path, (extractBack r s fuel v suffix).1 = some path ∧
      IndexedPath entries s path t ∧ TightIndexedPath r.distance path ∧
      path.length = r.distance v + suffix.length ∧
      (extractBack r s fuel v suffix).2 = 10 * r.distance v + 2 := by
  induction fuel generalizing v suffix with
  | zero =>
    by_cases hvs : v = s
    · subst v
      refine ⟨suffix, by simp [extractBack], hp, htight, ?_, ?_⟩ <;> simp [hc.2.1, extractBack]
    · obtain ⟨m, _, _, _, _, hd⟩ := hc.2.2.2.2 v hr hvs
      omega
  | succ fuel ih =>
    by_cases hvs : v = s
    · subst v
      refine ⟨suffix, by simp [extractBack], hp, htight, ?_, ?_⟩ <;> simp [hc.2.1, extractBack]
    · obtain ⟨m, hm, hvalid, hhead, hreached, hdist⟩ := hc.2.2.2.2 v hr hvs
      have hpath : IndexedPath entries m.tail (m :: suffix) t := by
        apply IndexedPath.cons m hvalid rfl
        rw [hhead]
        exact hp
      have hmtight : TightMove m.entry m.backward r.distance := by
        change r.distance m.head = r.distance m.tail + 1
        rw [hhead]
        omega
      have htight' : TightIndexedPath r.distance (m :: suffix) := by
        intro a ha
        rcases List.mem_cons.mp ha with h | h
        · subst a; exact hmtight
        · exact htight a h
      obtain ⟨path, hresult, hpathResult, hpathTight, hlen, hcost⟩ :=
        ih m.tail (m :: suffix) hreached (by omega) hpath htight'
      refine ⟨path, ?_, hpathResult, hpathTight, ?_, ?_⟩
      · simp [extractBack, hvs, hm, hresult]
      · simp only [List.length_cons] at hlen
        omega
      · simp only [extractBack, hvs, ite_false, hm, hcost]
        omega

/-- A correct search result yields a real indexed path, with the expected shortest
length and no repeated original arc index. -/
theorem predecessor_path_correct {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s t : Fin n) (hc : SearchCorrect entries s r)
    (hr : r.reached t = true) :
    ∃ path, predecessorPath r s t = some path ∧ IndexedPath entries s path t ∧
      path.length = shortestDistance entries s t ∧
      TightIndexedPath (shortestDistance entries s) path ∧
      (path.map (fun m => m.index.val)).Nodup := by
  obtain ⟨path, hresult, hp, _, hlen, _⟩ := extract_back_correct r s hc n t t [] hr
    (hc.2.2.2.1 t hr) (.nil _) (by intro m hm; simp at hm)
  have hlength : path.length = shortestDistance entries s t := by
    simpa [hc.2.2.1 t hr] using hlen
  have hshort := (shortest_distance_reachable entries s t ((hc.1 t).mp hr)).2
  have htight := shortest_indexed_path_tight entries s t path hp (by rw [hlength]; exact hshort)
  exact ⟨path, hresult, hp, hlength, htight, tight_path_indices_nodup _ hp htight⟩

/-- Exact successful reconstruction charge in the declared table-access model. -/
theorem predecessor_path_operations {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s t : Fin n) (hc : SearchCorrect entries s r)
    (hr : r.reached t = true) :
    (extractBack r s n t []).2 = 10 * shortestDistance entries s t + 2 := by
  obtain ⟨_, _, _, _, _, hcost⟩ := extract_back_correct r s hc n t t [] hr
    (hc.2.2.2.1 t hr) (.nil _) (by intro m hm; simp at hm)
  simpa [hc.2.2.1 t hr] using hcost

/-- Distinct record indices bound the reconstructed shortest path by E. -/
theorem predecessor_path_length_le_arcs {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s t : Fin n) (hc : SearchCorrect entries s r)
    (hr : r.reached t = true) : shortestDistance entries s t ≤ entries.length := by
  obtain ⟨path, _, _, hlen, _, hnd⟩ := predecessor_path_correct r s t hc hr
  have hsub : path.map (fun m => m.index.val) ⊆ List.range entries.length := by
    intro i hi
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr m.index.isLt
  have hb := hnd.length_le_of_subset hsub
  simpa [hlen] using hb

theorem predecessor_path_linear_cost {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s t : Fin n) (hc : SearchCorrect entries s r)
    (hr : r.reached t = true) :
    (extractBack r s n t []).2 ≤ 10 * entries.length + 2 := by
  rw [predecessor_path_operations r s t hc hr]
  have h := predecessor_path_length_le_arcs r s t hc hr
  omega

/-- The actual extracted predecessor path is accepted by bottleneck augmentation. -/
theorem predecessor_augmentation_exists {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (r : SearchResult entries) (hc : SearchCorrect entries s r)
    (hr : r.reached t = true) :
    ∃ (path : List (Move entries)) (result : List (Entry (Fin n))),
      predecessorPath r s t = some path ∧
      IndexedPath entries s path t ∧ path.length = shortestDistance entries s t ∧
      0 < bottleneck path ∧ augmentPath entries path (bottleneck path) = some result ∧
      TightAugmentTrace (shortestDistance entries s) (bottleneck path) entries s result t := by
  obtain ⟨path, hpath, hp, hlen, htight, _⟩ := predecessor_path_correct r s t hc hr
  obtain ⟨result, hresult, ht⟩ := tight_indexed_path_augmentation s t path _ hp htight
  exact ⟨path, result, hpath, hp, hlen,
    bottleneck_pos path (indexed_path_moves_valid hp), hresult, ht⟩

end Flow
end Paper2
