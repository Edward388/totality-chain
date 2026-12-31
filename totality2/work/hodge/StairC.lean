/-
  hodge/StairC.lean — HODGE goal HC-T1d-2c-7b-5b (staircase chains of the product complex): for simplices s1, s2 of
  the octahedral complex hodge/P1Oct.octK and a pattern pat of right steps (true) and up steps (false), with as many
  right steps as s1 has vertices after the first and as many up steps as s2 has (pats), the chain stairC s1 s2 pat
  walks from the first vertex of s1 x s2 to the last. Every such chain is a simplex of the product complex
  hodge/ProdOct.prodK, and its two projections are the vertex lists of s1 and s2 with repetitions (stairL): checked
  by a Boolean test evaluated by rfl in 26 pieces, one for each s1.
    pats, stairC, stairL, stairOK    the patterns, chains, projections and the test
    sc0 .. sc25, chunk               the pieces
    fm_mem                           membership in a flat map
    stair_ok                         every staircase chain lies in prodK and projects onto s1 and s2
  Lean 4 core plus hodge/ProdMap. Proofs by hand.
-/
import hodge.ProdMap

namespace StairC
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap ProdOct ProdMap

/-- The i-th entry of a list, d when out of range. -/
def nthD : List Nat → Nat → Nat → Nat
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: l, i + 1, d => nthD l i d

/-- The number of vertices after the first. -/
def lenP : List Nat → Nat
  | [] => 0
  | _ :: l => l.length

/-- The next index of a projection: a step of the own factor moves on, a step of the other factor stays. -/
def nxt : Bool → Bool → Nat → Nat
  | true, true, i => i + 1
  | false, false, i => i + 1
  | true, false, i => i
  | false, true, i => i

/-- The patterns with a right steps and b up steps, by structural recursion on the fuel n = a + b. -/
def patsF : Nat → Nat → Nat → List (List Bool)
  | 0, _, _ => [[]]
  | n + 1, a, b =>
    (match a with
      | 0 => []
      | a' + 1 => (patsF n a' b).map (fun p => true :: p)) ++
    (match b with
      | 0 => []
      | b' + 1 => (patsF n a b').map (fun p => false :: p))

/-- The patterns with a right steps and b up steps. -/
def pats (a b : Nat) : List (List Bool) := patsF (a + b) a b

/-- The staircase chain from the vertex pair (i, r). -/
def stairC (s1 s2 : Simp) : List Bool → Nat → Nat → Simp
  | [], i, r => [enc (nthD s1 i 0) (nthD s2 r 0)]
  | b :: pat, i, r => enc (nthD s1 i 0) (nthD s2 r 0) :: cond b (stairC s1 s2 pat (i + 1) r) (stairC s1 s2 pat i (r + 1))

/-- The projection of a staircase chain to one factor (side true: the first factor). -/
def stairL (s : Simp) (side : Bool) : List Bool → Nat → Simp
  | [], i => [nthD s i 0]
  | b :: pat, i => nthD s i 0 :: stairL s side pat (nxt b side i)

/-- The test: the chain is a chain over s1 x s2, and its projections are the staircase lists. -/
def stairOK (s1 s2 : Simp) (pat : List Bool) : Bool :=
  memL (stairC s1 s2 pat 0 0) (pth 10 s1 s2) && lsEq ((stairC s1 s2 pat 0 0).map p1) (stairL s1 true pat 0)
    && lsEq ((stairC s1 s2 pat 0 0).map p2) (stairL s2 false pat 0)

theorem diag1 : stairC [0] [0] [] 0 0 = [0] := rfl
theorem diag2 : pats 1 1 = [[true, false], [false, true]] := rfl
theorem diag3 : stairL [0, 1] true [true] 0 = [0, 1] := rfl
theorem diag4 : memL [0] (pth 10 [0] [0]) = true := rfl
theorem diag5 : stairOK [0] [0] [] = true := rfl
theorem diag6 : stairOK [0, 1] [0] [true] = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc0 : octK.all (fun s2 => (pats (lenP [0, 1, 4]) (lenP s2)).all (stairOK [0, 1, 4] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc1 : octK.all (fun s2 => (pats (lenP [1, 2, 4]) (lenP s2)).all (stairOK [1, 2, 4] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc2 : octK.all (fun s2 => (pats (lenP [2, 3, 4]) (lenP s2)).all (stairOK [2, 3, 4] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc3 : octK.all (fun s2 => (pats (lenP [0, 3, 4]) (lenP s2)).all (stairOK [0, 3, 4] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc4 : octK.all (fun s2 => (pats (lenP [0, 1, 5]) (lenP s2)).all (stairOK [0, 1, 5] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc5 : octK.all (fun s2 => (pats (lenP [1, 2, 5]) (lenP s2)).all (stairOK [1, 2, 5] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc6 : octK.all (fun s2 => (pats (lenP [2, 3, 5]) (lenP s2)).all (stairOK [2, 3, 5] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc7 : octK.all (fun s2 => (pats (lenP [0, 3, 5]) (lenP s2)).all (stairOK [0, 3, 5] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc8 : octK.all (fun s2 => (pats (lenP [0, 1]) (lenP s2)).all (stairOK [0, 1] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc9 : octK.all (fun s2 => (pats (lenP [1, 2]) (lenP s2)).all (stairOK [1, 2] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc10 : octK.all (fun s2 => (pats (lenP [2, 3]) (lenP s2)).all (stairOK [2, 3] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc11 : octK.all (fun s2 => (pats (lenP [0, 3]) (lenP s2)).all (stairOK [0, 3] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc12 : octK.all (fun s2 => (pats (lenP [0, 4]) (lenP s2)).all (stairOK [0, 4] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc13 : octK.all (fun s2 => (pats (lenP [1, 4]) (lenP s2)).all (stairOK [1, 4] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc14 : octK.all (fun s2 => (pats (lenP [2, 4]) (lenP s2)).all (stairOK [2, 4] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc15 : octK.all (fun s2 => (pats (lenP [3, 4]) (lenP s2)).all (stairOK [3, 4] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc16 : octK.all (fun s2 => (pats (lenP [0, 5]) (lenP s2)).all (stairOK [0, 5] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc17 : octK.all (fun s2 => (pats (lenP [1, 5]) (lenP s2)).all (stairOK [1, 5] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc18 : octK.all (fun s2 => (pats (lenP [2, 5]) (lenP s2)).all (stairOK [2, 5] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc19 : octK.all (fun s2 => (pats (lenP [3, 5]) (lenP s2)).all (stairOK [3, 5] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc20 : octK.all (fun s2 => (pats (lenP [0]) (lenP s2)).all (stairOK [0] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc21 : octK.all (fun s2 => (pats (lenP [1]) (lenP s2)).all (stairOK [1] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc22 : octK.all (fun s2 => (pats (lenP [2]) (lenP s2)).all (stairOK [2] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc23 : octK.all (fun s2 => (pats (lenP [3]) (lenP s2)).all (stairOK [3] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc24 : octK.all (fun s2 => (pats (lenP [4]) (lenP s2)).all (stairOK [4] s2)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sc25 : octK.all (fun s2 => (pats (lenP [5]) (lenP s2)).all (stairOK [5] s2)) = true := rfl

set_option maxHeartbeats 0 in
/-- The pieces, one for each simplex s1 of octK. -/
theorem chunk : ∀ s1, s1 ∈ octK → octK.all (fun s2 => (pats (lenP s1) (lenP s2)).all (stairOK s1 s2)) = true
  | _, List.Mem.head _ => sc0
  | _, List.Mem.tail _ (List.Mem.head _) => sc1
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)) => sc2
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) => sc3
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) => sc4
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) => sc5
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) => sc6
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) => sc7
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) => sc8
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) => sc9
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) => sc10
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) => sc11
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) => sc12
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) => sc13
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) => sc14
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) => sc15
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) => sc16
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) => sc17
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) => sc18
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) => sc19
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) => sc20
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) => sc21
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) => sc22
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) => sc23
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) => sc24
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) => sc25

theorem fm_mem {α β : Type} (f : α → List β) {x : β} {y : α} (hx : x ∈ f y) : ∀ {l : List α}, y ∈ l → x ∈ fm f l
  | _ :: _, List.Mem.head _ => List.mem_append_left _ hx
  | _ :: _, List.Mem.tail _ h => List.mem_append_right _ (fm_mem f hx h)

/-- **Every staircase chain lies in the product complex and projects onto s1 and s2.** -/
theorem stair_ok (s1 s2 : Simp) (h1 : s1 ∈ octK) (h2 : s2 ∈ octK) (pat : List Bool)
    (hp : pat ∈ pats (lenP s1) (lenP s2)) :
    stairC s1 s2 pat 0 0 ∈ prodK ∧ (stairC s1 s2 pat 0 0).map p1 = stairL s1 true pat 0
      ∧ (stairC s1 s2 pat 0 0).map p2 = stairL s2 false pat 0 := by
  have c1 := mem_of_all _ (chunk s1 h1) h2
  have c2 : stairOK s1 s2 pat = true := mem_of_all _ c1 hp
  have hm := memL_sound _ _ (and_l (and_l c2))
  refine ⟨fm_mem F (fm_mem (fun t => pth 10 s1 t) hm h2) h1, lsEq_sound _ _ (and_r (and_l c2)), lsEq_sound _ _ (and_r c2)⟩

end StairC

#print axioms StairC.nthD
#print axioms StairC.lenP
#print axioms StairC.nxt
#print axioms StairC.diag1
#print axioms StairC.diag2
#print axioms StairC.diag3
#print axioms StairC.diag4
#print axioms StairC.diag5
#print axioms StairC.diag6
#print axioms StairC.patsF
#print axioms StairC.pats
#print axioms StairC.stairC
#print axioms StairC.stairL
#print axioms StairC.stairOK
#print axioms StairC.sc0
#print axioms StairC.sc1
#print axioms StairC.sc2
#print axioms StairC.sc3
#print axioms StairC.sc4
#print axioms StairC.sc5
#print axioms StairC.sc6
#print axioms StairC.sc7
#print axioms StairC.sc8
#print axioms StairC.sc9
#print axioms StairC.sc10
#print axioms StairC.sc11
#print axioms StairC.sc12
#print axioms StairC.sc13
#print axioms StairC.sc14
#print axioms StairC.sc15
#print axioms StairC.sc16
#print axioms StairC.sc17
#print axioms StairC.sc18
#print axioms StairC.sc19
#print axioms StairC.sc20
#print axioms StairC.sc21
#print axioms StairC.sc22
#print axioms StairC.sc23
#print axioms StairC.sc24
#print axioms StairC.sc25
#print axioms StairC.chunk
#print axioms StairC.fm_mem
#print axioms StairC.stair_ok
