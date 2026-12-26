/-
  hodge/ProdOct.lean — HODGE goal HC-T1d-1 (the product complex for P^1 x P^1): the staircase triangulation of the
  product of the octahedral complex hodge/P1Oct.octK with itself. A vertex (v, w) is encoded as 6 v + w; for
  simplices s, t of octK the simplices over s x t are the monotone lattice chains through s x t with steps
  (1, 0), (0, 1), (1, 1) that project onto s and t (pth). The product complex has 2500 simplices; it is closed
  under faces, its simplices are strictly increasing and its vertices are below 36, checked by the Boolean test
  of hodge/P1Oct evaluated by rfl in 26 pieces (one for each s).
    enc, pth, fm, F, prodK     the generator
    prod_len                   2500 simplices
    ck0 .. ck25                the pieces of the check
    mem_app, mem_fm            membership in appended and flat-mapped lists
    chk_mem                    every simplex passes the test
    simpOK_eq, faceOK_eq       the tests unfolded for any complex
    prod_complex, prod_vert    the statements
  Lean 4 core plus hodge/P1Oct. Proofs by hand.
-/
import hodge.P1Oct

namespace ProdOct
open Open.HodgeF LibRat Open.RQ P1Oct

/-- The vertex (v, w) of the product, encoded as 6 v + w. -/
def enc (v w : Nat) : Nat := v * 6 + w

/-- The monotone lattice chains from the first pair to the last pair of s x t that project onto s and t (fuel n). -/
def pth : Nat → List Nat → List Nat → List (List Nat)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, _ :: _, [] => []
  | n + 1, a :: s, b :: t =>
    (match s, t with
      | [], [] => [[]]
      | x :: s', [] => pth n (x :: s') [b]
      | [], y :: t' => pth n [a] (y :: t')
      | x :: s', y :: t' => pth n (x :: s') (b :: y :: t') ++ pth n (a :: x :: s') (y :: t') ++ pth n (x :: s') (y :: t')).map
      (fun c => enc a b :: c)

/-- Flat map. -/
def fm {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: l => f x ++ fm f l

/-- The simplices over s x t for all t. -/
def F (s : Simp) : List Simp := fm (fun t => pth 10 s t) octK

/-- The product complex. -/
def prodK : List Simp := fm F octK

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem prod_len : prodK.length = 2500 := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck0 : (F [0, 1, 4]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck1 : (F [1, 2, 4]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck2 : (F [2, 3, 4]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck3 : (F [0, 3, 4]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck4 : (F [0, 1, 5]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck5 : (F [1, 2, 5]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck6 : (F [2, 3, 5]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck7 : (F [0, 3, 5]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck8 : (F [0, 1]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck9 : (F [1, 2]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck10 : (F [2, 3]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck11 : (F [0, 3]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck12 : (F [0, 4]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck13 : (F [1, 4]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck14 : (F [2, 4]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck15 : (F [3, 4]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck16 : (F [0, 5]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck17 : (F [1, 5]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck18 : (F [2, 5]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck19 : (F [3, 5]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck20 : (F [0]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck21 : (F [1]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck22 : (F [2]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck23 : (F [3]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck24 : (F [4]).all (simpOK prodK 36) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ck25 : (F [5]).all (simpOK prodK 36) = true := rfl

theorem mem_app {α : Type} {x : α} : ∀ {a b : List α}, x ∈ a ++ b → x ∈ a ∨ x ∈ b
  | [], _, h => Or.inr h
  | _ :: _, _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: _, _, List.Mem.tail _ h =>
    match mem_app h with
    | Or.inl h' => Or.inl (List.Mem.tail _ h')
    | Or.inr h' => Or.inr h'

theorem mem_fm {α β : Type} (f : α → List β) {x : β} : ∀ {l : List α}, x ∈ fm f l → ∃ y, y ∈ l ∧ x ∈ f y
  | [], h => nomatch h
  | y :: _, h =>
    match mem_app h with
    | Or.inl h' => ⟨y, List.Mem.head _, h'⟩
    | Or.inr h' =>
      match mem_fm f h' with
      | ⟨z, hz, hx⟩ => ⟨z, List.Mem.tail _ hz, hx⟩

set_option maxHeartbeats 0 in
/-- The pieces, one for each simplex s of octK. -/
theorem chunk : ∀ s, s ∈ octK → (F s).all (simpOK prodK 36) = true
  | _, List.Mem.head _ => ck0
  | _, List.Mem.tail _ (List.Mem.head _) => ck1
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)) => ck2
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) => ck3
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) => ck4
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) => ck5
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) => ck6
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) => ck7
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) => ck8
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) => ck9
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) => ck10
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) => ck11
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) => ck12
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) => ck13
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) => ck14
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) => ck15
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) => ck16
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) => ck17
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) => ck18
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) => ck19
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) => ck20
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) => ck21
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) => ck22
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) => ck23
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) => ck24
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) => ck25

set_option maxHeartbeats 0 in
/-- **Every simplex of the product passes the Boolean test.** -/
theorem chk_mem (s : Simp) (hs : s ∈ prodK) : simpOK prodK 36 s = true :=
  match mem_fm F hs with
  | ⟨y, hy, hx⟩ => mem_of_all (simpOK prodK 36) (chunk y hy) hx

/-- simpOK unfolded, for any complex (so that the kernel never unfolds prodK). -/
theorem simpOK_eq (K : List Simp) (V : Nat) (s : Simp) :
    simpOK K V s = (neNil s && incrB s && faceOK K s && s.all (fun v => Nat.blt v V)) := rfl

/-- faceOK unfolded, for any complex. -/
theorem faceOK_eq (K : List Simp) (s : Simp) :
    faceOK K s = allB (fun i => Nat.blt s.length 2 || memL (eraseAt s i) K) s.length := rfl

set_option maxHeartbeats 0 in
/-- **The product complex is a simplicial complex.** -/
theorem prod_complex : IsComplex prodK := by
  refine ⟨fun s hs => ?_, fun s hs i hi h2 => ?_⟩
  · have h : (neNil s && incrB s && faceOK prodK s && s.all (fun v => Nat.blt v 36)) = true := (simpOK_eq prodK 36 s) ▸ chk_mem s hs
    exact ⟨neNil_sound s (and_l (and_l (and_l h))), incrB_sound s (and_r (and_l (and_l h)))⟩
  · have h : (neNil s && incrB s && faceOK prodK s && s.all (fun v => Nat.blt v 36)) = true := (simpOK_eq prodK 36 s) ▸ chk_mem s hs
    have hf : (Nat.blt s.length 2 || memL (eraseAt s i) prodK) = true :=
      allB_of (fun i => Nat.blt s.length 2 || memL (eraseAt s i) prodK) s.length ((faceOK_eq prodK s) ▸ and_r (and_l h)) i hi
    rw [two_le_false s.length h2] at hf
    exact memL_sound _ prodK hf

set_option maxHeartbeats 0 in
/-- **Every vertex index of the product is below 36.** -/
theorem prod_vert : ∀ s, s ∈ prodK → ∀ v, v ∈ s → v < 36 := fun s hs v hv => by
  have h : (neNil s && incrB s && faceOK prodK s && s.all (fun v => Nat.blt v 36)) = true :=
    (simpOK_eq prodK 36 s) ▸ chk_mem s hs
  have hv' : Nat.blt v 36 = true := mem_of_all (fun v => Nat.blt v 36) (and_r h) hv
  exact Nat.le_of_ble_eq_true hv'

end ProdOct

#print axioms ProdOct.enc
#print axioms ProdOct.pth
#print axioms ProdOct.fm
#print axioms ProdOct.prodK
#print axioms ProdOct.prod_len
#print axioms ProdOct.ck0
#print axioms ProdOct.ck1
#print axioms ProdOct.ck2
#print axioms ProdOct.ck3
#print axioms ProdOct.ck4
#print axioms ProdOct.ck5
#print axioms ProdOct.ck6
#print axioms ProdOct.ck7
#print axioms ProdOct.ck8
#print axioms ProdOct.ck9
#print axioms ProdOct.ck10
#print axioms ProdOct.ck11
#print axioms ProdOct.ck12
#print axioms ProdOct.ck13
#print axioms ProdOct.ck14
#print axioms ProdOct.ck15
#print axioms ProdOct.ck16
#print axioms ProdOct.ck17
#print axioms ProdOct.ck18
#print axioms ProdOct.ck19
#print axioms ProdOct.ck20
#print axioms ProdOct.ck21
#print axioms ProdOct.ck22
#print axioms ProdOct.ck23
#print axioms ProdOct.ck24
#print axioms ProdOct.ck25
#print axioms ProdOct.mem_app
#print axioms ProdOct.mem_fm
#print axioms ProdOct.chunk
#print axioms ProdOct.chk_mem
#print axioms ProdOct.simpOK_eq
#print axioms ProdOct.faceOK_eq
#print axioms ProdOct.prod_complex
#print axioms ProdOct.prod_vert
