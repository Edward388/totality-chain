/-
  lib/PolyShift2.lean — T46 shared library: Taylor-shift certificates for polynomials in two variables.
  A polynomial is a list (in x) of coefficient lists (in y); it is shifted to the corner of each rectangle cell,
  split by signs, and bounded by the corner values Q⁺(0, 0) − Q⁻(h1 − l1, h2 − l2).
    ev2, addLL, smulLL, shiftX, shift2     evaluation, sum, scalar multiple, shift in x, shift in both variables
    ev2_addLL, ev2_smulLL, shiftX_ev, shiftY_ev, shift2_ev   ev2 (shift2 l m P) u v = ev2 P (l + u) (m + v)
    AllNN2, ev2_nn, ev2_mono   nonnegative coefficients: ev2 ≥ 0 and nondecreasing in both variables on x, y ≥ 0
    cell_shift2   the corner bound on a rectangle cell
    posLL, negLL, split_ev2, allnn2_sound, ccell2, ccell2_ok, tchk2, tchk2_holds, tchk2_sound   Boolean certificate over Q
      on the bisection trees XTree of lib/PolyTree
    ex_sq2        (x − 1)^2 + (y − 1)^2 ≥ 0 on [1, 2]^2 with one cell (the unshifted lib/PolyCells2 test fails)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyTree

namespace LibPolyShift2
open DetChain YMChain LibORingBnd LibRing LibPolyShift LibPolyTree

section
variable {R : Type} (K : DetChain.CRing R)

/-- P(x, y) = Σ_i (Σ_j P_ij y^j) x^i. -/
def ev2 : List (List R) → R → R → R
  | [], _, _ => K.zero
  | c :: cs, x, y => K.add (ev K c y) (K.mul x (ev2 cs x y))

def addLL : List (List R) → List (List R) → List (List R)
  | [], q => q
  | a :: p, q => match q with
    | [] => a :: p
    | b :: q' => addL K a b :: addLL p q'

def smulLL (c : R) (P : List (List R)) : List (List R) := P.map (smulL K c)

def shiftX (l : R) : List (List R) → List (List R)
  | [] => []
  | c :: cs => addLL K (addLL K [c] (smulLL K l (shiftX l cs))) ([] :: shiftX l cs)

def shift2 (l m : R) (P : List (List R)) : List (List R) := shiftX K l (P.map (shift K m))

theorem ev2_addLL (x y : R) : ∀ p q, ev2 K (addLL K p q) x y = K.add (ev2 K p x y) (ev2 K q x y)
  | [], q => by show ev2 K q x y = K.add K.zero (ev2 K q x y); lib_ring
  | a :: p, [] => by show ev2 K (a :: p) x y = K.add (ev2 K (a :: p) x y) K.zero; lib_ring
  | a :: p, b :: q => by
    show K.add (ev K (addL K a b) y) (K.mul x (ev2 K (addLL K p q) x y))
      = K.add (K.add (ev K a y) (K.mul x (ev2 K p x y))) (K.add (ev K b y) (K.mul x (ev2 K q x y)))
    rw [ev2_addLL x y p q, ev_addL]; lib_ring

theorem ev2_smulLL (c x y : R) : ∀ P, ev2 K (smulLL K c P) x y = K.mul c (ev2 K P x y)
  | [] => by show K.zero = K.mul c K.zero; lib_ring
  | a :: P => by
    show K.add (ev K (smulL K c a) y) (K.mul x (ev2 K (smulLL K c P) x y)) = K.mul c (K.add (ev K a y) (K.mul x (ev2 K P x y)))
    rw [ev2_smulLL c x y P, ev_smulL]; lib_ring

theorem shiftX_ev (l u y : R) : ∀ P, ev2 K (shiftX K l P) u y = ev2 K P (K.add l u) y
  | [] => rfl
  | c :: cs => by
    show ev2 K (addLL K (addLL K [c] (smulLL K l (shiftX K l cs))) ([] :: shiftX K l cs)) u y = _
    rw [ev2_addLL, ev2_addLL, ev2_smulLL]
    show K.add (K.add (K.add (ev K c y) (K.mul u K.zero)) (K.mul l (ev2 K (shiftX K l cs) u y)))
        (K.add K.zero (K.mul u (ev2 K (shiftX K l cs) u y)))
      = K.add (ev K c y) (K.mul (K.add l u) (ev2 K cs (K.add l u) y))
    rw [shiftX_ev l u y cs]; lib_ring

theorem shiftY_ev (m x v : R) : ∀ P, ev2 K (P.map (shift K m)) x v = ev2 K P x (K.add m v)
  | [] => rfl
  | c :: cs => by
    show K.add (ev K (shift K m c) v) (K.mul x (ev2 K (cs.map (shift K m)) x v)) = _
    rw [shift_ev, shiftY_ev m x v cs]; rfl

/-- **Taylor shift in two variables.** -/
theorem shift2_ev (l m u v : R) (P : List (List R)) : ev2 K (shift2 K l m P) u v = ev2 K P (K.add l u) (K.add m v) := by
  show ev2 K (shiftX K l (P.map (shift K m))) u v = _
  rw [shiftX_ev, shiftY_ev]
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def AllNN2 : List (List R) → Prop
  | [] => True
  | c :: cs => And (AllNN K O c) (AllNN2 cs)

theorem ev2_nn {x y : R} (hx : O.le K.zero x) (hy : O.le K.zero y) : ∀ P, AllNN2 K O P → O.le K.zero (ev2 K P x y)
  | [], _ => O.le_refl _
  | c :: cs, ⟨hc, hcs⟩ => le_congr K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (ev_nn K O hy c hc) (O.mul_nonneg _ _ hx (ev2_nn hx hy cs hcs)))

theorem ev2_mono {x x' y y' : R} (hx : O.le K.zero x) (hxx : O.le x x') (hy : O.le K.zero y) (hyy : O.le y y') :
    ∀ P, AllNN2 K O P → O.le (ev2 K P x y) (ev2 K P x' y')
  | [], _ => O.le_refl _
  | c :: cs, ⟨hc, hcs⟩ => O.add_le_add _ _ _ _ (ev_mono K O hy hyy c hc)
      (LibORingShrink.mul_mono K O hx (ev2_nn K O hx hy cs hcs) hxx (ev2_mono hx hxx hy hyy cs hcs))

/-- **Corner bound on a rectangle cell.** -/
theorem cell_shift2 (P qp qn : List (List R)) (l1 h1 l2 h2 x y : R)
    (hq : ∀ u v, ev2 K (shift2 K l1 l2 P) u v = K.add (ev2 K qp u v) (K.neg (ev2 K qn u v)))
    (hp : AllNN2 K O qp) (hn : AllNN2 K O qn) (hx0 : O.le l1 x) (hx1 : O.le x h1) (hy0 : O.le l2 y) (hy1 : O.le y h2) :
    O.le (K.add (ev2 K qp K.zero K.zero) (K.neg (ev2 K qn (K.add h1 (K.neg l1)) (K.add h2 (K.neg l2))))) (ev2 K P x y) := by
  have hu : O.le K.zero (K.add x (K.neg l1)) := le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hx0 (O.le_refl (K.neg l1)))
  have hu1 : O.le (K.add x (K.neg l1)) (K.add h1 (K.neg l1)) := O.add_le_add _ _ _ _ hx1 (O.le_refl (K.neg l1))
  have hv : O.le K.zero (K.add y (K.neg l2)) := le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hy0 (O.le_refl (K.neg l2)))
  have hv1 : O.le (K.add y (K.neg l2)) (K.add h2 (K.neg l2)) := O.add_le_add _ _ _ _ hy1 (O.le_refl (K.neg l2))
  have ex : x = K.add l1 (K.add x (K.neg l1)) := by lib_ring
  have ey : y = K.add l2 (K.add y (K.neg l2)) := by lib_ring
  have e : ev2 K P x y = K.add (ev2 K qp (K.add x (K.neg l1)) (K.add y (K.neg l2))) (K.neg (ev2 K qn (K.add x (K.neg l1)) (K.add y (K.neg l2)))) := by
    rw [← hq, shift2_ev, ← ex, ← ey]
  rw [e]
  exact O.add_le_add _ _ _ _ (ev2_mono K O (O.le_refl K.zero) hu (O.le_refl K.zero) hv qp hp)
    (le_neg K O (ev2_mono K O hu hu1 hv hv1 qn hn))
end

open LibRat LibRatORing LibLDLCheck LibPolyCells

def posLL (P : List (List Q)) : List (List Q) := P.map posL
def negLL (P : List (List Q)) : List (List Q) := P.map negL

theorem split_ev2 (x y : Q) : ∀ P, ev2 ratR P x y = ratR.add (ev2 ratR (posLL P) x y) (ratR.neg (ev2 ratR (negLL P) x y))
  | [] => by show ratR.zero = ratR.add ratR.zero (ratR.neg ratR.zero); lib_ring
  | c :: cs => by
    show ratR.add (ev ratR c y) (ratR.mul x (ev2 ratR cs x y))
      = ratR.add (ratR.add (ev ratR (posL c) y) (ratR.mul x (ev2 ratR (posLL cs) x y)))
        (ratR.neg (ratR.add (ev ratR (negL c) y) (ratR.mul x (ev2 ratR (negLL cs) x y))))
    rw [split_ev2 x y cs, split_ev y c]
    generalize ev ratR (posL c) y = a; generalize ev ratR (negL c) y = b
    generalize ev2 ratR (posLL cs) x y = a'; generalize ev2 ratR (negLL cs) x y = b'
    lib_ring

def allnn2 : List (List Q) → Bool
  | [] => true
  | c :: cs => allnn c && allnn2 cs

theorem allnn2_sound : ∀ P, allnn2 P = true → AllNN2 ratR ratO P
  | [], _ => trivial
  | c :: cs, h => ⟨allnn_sound c (andl _ _ h), allnn2_sound cs (andr _ _ h)⟩

/-- corner test on one rectangle cell. -/
def ccell2 (P : List (List Q)) (l1 h1 l2 h2 : Q) : Bool :=
  allnn2 (posLL (shift2 ratR l1 l2 P)) && allnn2 (negLL (shift2 ratR l1 l2 P)) &&
    nnQ (ratR.add (ev2 ratR (posLL (shift2 ratR l1 l2 P)) ratR.zero ratR.zero)
      (ratR.neg (ev2 ratR (negLL (shift2 ratR l1 l2 P)) (ratR.add h1 (ratR.neg l1)) (ratR.add h2 (ratR.neg l2)))))

theorem ccell2_ok (P : List (List Q)) (l1 h1 l2 h2 : Q) (hc : ccell2 P l1 h1 l2 h2 = true) :
    ∀ x y, ratO.le l1 x → ratO.le x h1 → ratO.le l2 y → ratO.le y h2 → ratO.le ratR.zero (ev2 ratR P x y) :=
  fun x y hx0 hx1 hy0 hy1 => ratO.le_trans _ _ _ (nnQ_sound _ (andr _ _ hc))
    (cell_shift2 ratR ratO P _ _ l1 h1 l2 h2 x y (fun u v => split_ev2 u v _)
      (allnn2_sound _ (andl _ _ (andl _ _ hc))) (allnn2_sound _ (andr _ _ (andl _ _ hc))) hx0 hx1 hy0 hy1)

/-- y-tree test for a fixed x-cell. -/
def ychk (P : List (List Q)) (l1 h1 : Q) : BTree Q → Q → Q → Bool
  | BTree.leaf, l2, h2 => ccell2 P l1 h1 l2 h2
  | BTree.node m L Rt, l2, h2 => ychk P l1 h1 L l2 m && ychk P l1 h1 Rt m h2

/-- x-tree of y-trees. -/
def tchk2 (P : List (List Q)) : XTree Q → Q → Q → Q → Q → Bool
  | XTree.leaf ty, l, h, l2, h2 => ychk P l h ty l2 h2
  | XTree.node m L Rt, l, h, l2, h2 => tchk2 P L l m l2 h2 && tchk2 P Rt m h l2 h2

theorem ychk_holds (P : List (List Q)) (l1 h1 : Q) : ∀ t l2 h2, ychk P l1 h1 t l2 h2 = true →
    holds (fun a b => ccell2 P l1 h1 a b = true) t l2 h2
  | BTree.leaf, _, _, hc => hc
  | BTree.node m L Rt, l2, h2, hc => ⟨ychk_holds P l1 h1 L l2 m (andl _ _ hc), ychk_holds P l1 h1 Rt m h2 (andr _ _ hc)⟩

theorem tchk2_holds (P : List (List Q)) : ∀ t l h l2 h2, tchk2 P t l h l2 h2 = true →
    holds2 (fun a b c d => ccell2 P a b c d = true) t l h l2 h2
  | XTree.leaf ty, l, h, l2, h2, hc => ychk_holds P l h ty l2 h2 hc
  | XTree.node m L Rt, l, h, l2, h2, hc => ⟨tchk2_holds P L l m l2 h2 (andl _ _ hc), tchk2_holds P Rt m h l2 h2 (andr _ _ hc)⟩

/-- **Adaptive two-variable certificate over Q.** -/
theorem tchk2_sound (P : List (List Q)) (t : XTree Q) (l h l2 h2 : Q) (hc : tchk2 P t l h l2 h2 = true) :
    ∀ x y, ratO.le l x → ratO.le x h → ratO.le l2 y → ratO.le y h2 → ratO.le ratR.zero (ev2 ratR P x y) :=
  tree_cover2 ratR ratO _ _ (fun a b c d hab => ccell2_ok P a b c d hab) t l h l2 h2 (tchk2_holds P t l h l2 h2 hc)

/-- **Example: (x − 1)^2 + (y − 1)^2 ≥ 0 on [1, 2]^2 with one cell.** -/
theorem ex_sq2 : ∀ x y, ratO.le ratR.one x → ratO.le x (mkQ 2 0) → ratO.le ratR.one y → ratO.le y (mkQ 2 0) →
    ratO.le ratR.zero (ev2 ratR [[mkQ 2 0, mkQ (-2) 0, ratR.one], [mkQ (-2) 0], [ratR.one]] x y) :=
  tchk2_sound _ (XTree.leaf BTree.leaf) _ _ _ _ rfl

end LibPolyShift2

#print axioms LibPolyShift2.ev2_addLL
#print axioms LibPolyShift2.ev2_smulLL
#print axioms LibPolyShift2.shiftX_ev
#print axioms LibPolyShift2.shiftY_ev
#print axioms LibPolyShift2.shift2_ev
#print axioms LibPolyShift2.ev2_nn
#print axioms LibPolyShift2.ev2_mono
#print axioms LibPolyShift2.cell_shift2
#print axioms LibPolyShift2.split_ev2
#print axioms LibPolyShift2.allnn2_sound
#print axioms LibPolyShift2.ccell2_ok
#print axioms LibPolyShift2.ychk_holds
#print axioms LibPolyShift2.tchk2_holds
#print axioms LibPolyShift2.tchk2_sound
#print axioms LibPolyShift2.ex_sq2
