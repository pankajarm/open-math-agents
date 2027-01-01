import OMAStatements.S_oeis_a307182_c2

open OMA.S_oeis_a307182_c2

private def order : Rows :=
  [[8,11,9,10],[7,12,9,11],[9,13,6,10],[13,9,12,5],[8,6,5,7],
   [3,12,4,13],[2,13,4,10],[4,12,1,11],[0,10,4,11],[1,3,2,0],
   [6,8,0,2],[1,0,8,7],[5,3,1,7],[6,2,3,5]]

private def cells : Rows :=
  [[0,10,8],[0,9,2,10],[0,11,1,9],[0,8,11],[8,4,7,11],[8,10,6,4],
   [9,3,13,2],[9,1,12,3],[1,11,7],[1,7,12],[7,4,5,12],[2,6,10],
   [2,13,6],[6,13,5,4],[3,5,13],[3,12,5]]

private theorem allVertices : (List.range order.length).all (localCheck order) = true := by
  decide

private theorem allFaces : cells.all (facial order) = true := by
  decide

private theorem uniqueDarts : (cells.flatMap along).Nodup := by
  decide

private theorem lower (n k : Nat) (h : deletion n k) : n*(n-1)+4 ≤ 4*n+k := by
  obtain ⟨e,f,edges,euler,girth⟩ := h
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a307182_c2.main := by
  refine ⟨⟨order,cells,?_⟩, lower, ?_, ?_⟩
  · exact ⟨rfl,allVertices,allFaces,uniqueDarts,by decide,rfl⟩
  · exact ⟨16,8,by decide⟩
  · intro k hk
    have := lower 5 k hk
    omega
