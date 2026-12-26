/-
  ym/TorLink — T45, CL1-b3, step 4a2 (ii): abelian links on a two-dimensional torus with prescribed plaquettes.  Rotations are pairs
  (re, im) with the product cm of ym/RotCross.
    Pp f j    the product f(0) ⋯ f(j−1)
    tor       **links u0, u1 on the torus n0 × n1 whose plaquette at (x, y) is f(y n0 + x)**, when the product of all f is 1
    gs        the flux sequence: M rotations r, one rotation −r^{−M}, then 1
    fs_prod   with the sign −1 at the place 0 the product of the first N terms is 1, for every N > M
    gs_def    every term has 1 − re ≤ 2t²
    flux      **for N = 2(H+1), t ≥ 1/(H+1): a sequence of unit rotations with product 1 after the sign, each with 1 − re ≤ 2t²**
  Lean 4 core only, no axioms.
-/
import ym.RotCross

namespace TorLink

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SphPos
open SU2Char (cN)
open TwistBox (inc)
open RotCross (cm pe rr rr_un cp rot_cross r_small nn)

def cj (x : Q × Q) : Q × Q := (x.1, ratR.neg x.2)
def I1 : Q × Q := (ratR.one, ratR.zero)
def ne (x : Q × Q) : Q × Q := (ratR.neg x.1, ratR.neg x.2)
def nq (x : Q × Q) : Q := ratR.add (ratR.mul x.1 x.1) (ratR.mul x.2 x.2)

theorem nq_cm (x y : Q × Q) : nq (cm x y) = ratR.mul (nq x) (nq y) := by
  dsimp only [nq, cm]
  lib_ring

theorem nq_cj (x : Q × Q) : nq (cj x) = nq x := by
  dsimp only [nq, cj]
  lib_ring

theorem nq_ne (x : Q × Q) : nq (ne x) = nq x := by
  dsimp only [nq, ne]
  lib_ring

theorem nq_I : nq I1 = ratR.one := by
  dsimp only [nq, I1]
  lib_ring

theorem un_cm (x y : Q × Q) (hx : nq x = ratR.one) (hy : nq y = ratR.one) : nq (cm x y) = ratR.one := by
  rw [nq_cm, hx, hy]
  lib_ring

/-- the partial products -/
def Pp (f : Nat → Q × Q) : Nat → Q × Q
  | 0 => I1
  | j + 1 => cm (Pp f j) (f j)

theorem un_P (f : Nat → Q × Q) (hf : ∀ i, nq (f i) = ratR.one) : ∀ j, nq (Pp f j) = ratR.one
  | 0 => nq_I
  | j + 1 => un_cm _ _ (un_P f hf j) (hf j)

/-! ## the torus -/

def u0 (f : Nat → Q × Q) (n0 x y : Nat) : Q × Q := if x + 1 = n0 then cj (Pp f (y * n0)) else I1
def u1 (f : Nat → Q × Q) (n0 x y : Nat) : Q × Q := cm (Pp f (y * n0 + x)) (cj (Pp f (y * n0)))

/-- the plaquette of four rotations -/
def pl (a b c d : Q × Q) : Q × Q := cm (cm (cm a b) (cj c)) (cj d)

theorem k1 (A B f : Q × Q) (hA : nq A = ratR.one) (hB : nq B = ratR.one) : pl I1 (cm (cm B f) (cj A)) I1 (cm B (cj A)) = f := by
  refine Eq.trans (b := (ratR.mul (ratR.mul (nq A) (nq B)) f.1, ratR.mul (ratR.mul (nq A) (nq B)) f.2)) ?_ ?_
  · dsimp only [pl, cm, cj, I1, nq]
    exact pe (by lib_ring) (by lib_ring)
  · rw [hA, hB]
    show _ = (f.1, f.2)
    exact pe (by lib_ring) (by lib_ring)

theorem k2 (A B f : Q × Q) (hA : nq A = ratR.one) (hB : nq B = ratR.one) : pl (cj A) (cm A (cj A)) (cj (cm B f)) (cm B (cj A)) = f := by
  refine Eq.trans (b := (ratR.mul (ratR.mul (ratR.mul (nq A) (nq A)) (nq B)) f.1, ratR.mul (ratR.mul (ratR.mul (nq A) (nq A)) (nq B)) f.2)) ?_ ?_
  · dsimp only [pl, cm, cj, nq]
    exact pe (by lib_ring) (by lib_ring)
  · rw [hA, hB]
    show _ = (f.1, f.2)
    exact pe (by lib_ring) (by lib_ring)

/-- **the links with the prescribed plaquettes** -/
theorem tor (f : Nat → Q × Q) (hf : ∀ i, nq (f i) = ratR.one) (n0 n1 x y : Nat) (hx : x < n0) (hy : y < n1) (hP : Pp f (n1 * n0) = I1) :
    pl (u0 f n0 x y) (u1 f n0 (inc n0 x) y) (u0 f n0 x (inc n1 y)) (u1 f n0 x y) = f (y * n0 + x) := by
  have uA := un_P f hf (y * n0)
  have uB := un_P f hf (y * n0 + x)
  cases Nat.decEq (x + 1) n0 with
  | isFalse h =>
    have e0 : ∀ y', u0 f n0 x y' = I1 := fun y' => if_neg h
    have e1 : inc n0 x = x + 1 := if_neg h
    rw [e0, e0, e1]
    exact k1 _ _ _ uA uB
  | isTrue h =>
    have e0 : ∀ y', u0 f n0 x y' = cj (Pp f (y' * n0)) := fun y' => if_pos h
    have e1 : inc n0 x = 0 := if_pos h
    have e2 : Pp f (inc n1 y * n0) = cm (Pp f (y * n0 + x)) (f (y * n0 + x)) := by
      have s : (y + 1) * n0 = y * n0 + x + 1 := by
        rw [← h]
        lib_nat
      cases Nat.decEq (y + 1) n1 with
      | isFalse g =>
        rw [show inc n1 y = y + 1 from if_neg g, s]
        rfl
      | isTrue g =>
        rw [show inc n1 y = 0 from if_pos g, Nat.zero_mul]
        rw [← g, s] at hP
        exact hP.symm
    rw [e0, e0, e1, e2]
    exact k2 _ _ _ uA uB

theorem un_u0 (f : Nat → Q × Q) (hf : ∀ i, nq (f i) = ratR.one) (n0 x y : Nat) : nq (u0 f n0 x y) = ratR.one := by
  unfold u0
  cases Nat.decEq (x + 1) n0 with
  | isTrue h => rw [if_pos h, nq_cj]; exact un_P f hf _
  | isFalse h => rw [if_neg h]; exact nq_I

theorem un_u1 (f : Nat → Q × Q) (hf : ∀ i, nq (f i) = ratR.one) (n0 x y : Nat) : nq (u1 f n0 x y) = ratR.one :=
  un_cm _ _ (un_P f hf _) (by rw [nq_cj]; exact un_P f hf _)

/-! ## the flux sequence -/

def gs (r : Q × Q) (M i : Nat) : Q × Q := if i < M then r else if i = M then ne (cj (cp r M)) else I1

/-- the sequence with the sign at the place 0 -/
def fs (r : Q × Q) (M : Nat) : Nat → Q × Q
  | 0 => ne (gs r M 0)
  | i + 1 => gs r M (i + 1)

theorem un_cp (r : Q × Q) (hr : nq r = ratR.one) : ∀ m, nq (cp r m) = ratR.one
  | 0 => nq_I
  | m + 1 => un_cm _ _ (un_cp r hr m) hr

theorem un_gs (r : Q × Q) (hr : nq r = ratR.one) (M i : Nat) : nq (gs r M i) = ratR.one := by
  unfold gs
  cases Nat.decLt i M with
  | isTrue h => rw [if_pos h]; exact hr
  | isFalse h =>
    rw [if_neg h]
    cases Nat.decEq i M with
    | isTrue g => rw [if_pos g, nq_ne, nq_cj]; exact un_cp r hr M
    | isFalse g => rw [if_neg g]; exact nq_I

theorem un_fs (r : Q × Q) (hr : nq r = ratR.one) (M : Nat) : ∀ i, nq (fs r M i) = ratR.one
  | 0 => by
    show nq (ne (gs r M 0)) = ratR.one
    rw [nq_ne]
    exact un_gs r hr M 0
  | i + 1 => un_gs r hr M (i + 1)

theorem p_lo (r : Q × Q) (M : Nat) : ∀ j, j ≤ M → Pp (gs r M) j = cp r j
  | 0, _ => rfl
  | j + 1, h => by
    show cm (Pp (gs r M) j) (gs r M j) = cm (cp r j) r
    rw [p_lo r M j (Nat.le_of_succ_le h), show gs r M j = r from if_pos h]

theorem p_hi (r : Q × Q) (hr : nq r = ratR.one) (M : Nat) : ∀ j, Pp (gs r M) (M + 1 + j) = ne I1
  | 0 => by
    show cm (Pp (gs r M) M) (gs r M M) = ne I1
    have e : gs r M M = ne (cj (cp r M)) := (if_neg (Nat.lt_irrefl M)).trans (if_pos rfl)
    have u := un_cp r hr M
    rw [p_lo r M M (Nat.le_refl M), e]
    refine Eq.trans (b := (ratR.neg (nq (cp r M)), ratR.neg ratR.zero)) ?_ (by rw [u]; rfl)
    dsimp only [cm, ne, cj, nq]
    exact pe (by lib_ring) (by lib_ring)
  | j + 1 => by
    show cm (Pp (gs r M) (M + 1 + j)) (gs r M (M + 1 + j)) = ne I1
    have g : M < M + 1 + j := Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_add_right (M + 1) j)
    have e : gs r M (M + 1 + j) = I1 := (if_neg (fun h => Nat.lt_irrefl _ (Nat.lt_trans g h))).trans (if_neg (fun h => by
      rw [h] at g
      exact Nat.lt_irrefl M g))
    rw [p_hi r hr M j, e]
    dsimp only [cm, ne, I1]
    exact pe (by lib_ring) (by lib_ring)

theorem p_ne (r : Q × Q) (M : Nat) : ∀ j, Pp (fs r M) (j + 1) = ne (Pp (gs r M) (j + 1))
  | 0 => by
    show cm I1 (ne (gs r M 0)) = ne (cm I1 (gs r M 0))
    dsimp only [cm, ne, I1]
    exact pe (by lib_ring) (by lib_ring)
  | j + 1 => by
    show cm (Pp (fs r M) (j + 1)) (gs r M (j + 1)) = ne (cm (Pp (gs r M) (j + 1)) (gs r M (j + 1)))
    rw [p_ne r M j]
    dsimp only [cm, ne]
    exact pe (by lib_ring) (by lib_ring)

/-- **the product after the sign** -/
theorem fs_prod (r : Q × Q) (hr : nq r = ratR.one) (M N : Nat) (h : M < N) : Pp (fs r M) N = I1 := by
  obtain ⟨j, e⟩ := TwPoin.ex_add (M + 1) N h
  rw [e, show M + 1 + j = M + j + 1 from Nat.add_right_comm M 1 j, p_ne, show M + j + 1 = M + 1 + j from (Nat.add_right_comm M 1 j).symm, p_hi r hr M j]
  dsimp only [ne, I1]
  exact pe (by lib_ring) (by lib_ring)

/-- **the size of the fluxes** -/
theorem gs_def (t : Q) (M : Nat) (h : ratO.le (ratR.add (cp (rr t) M).1 (rr t).1) ratR.zero) (i : Nat) :
    ratO.le (ratR.add ratR.one (ratR.neg (gs (rr t) M i).1)) (ratR.add (ratR.mul t t) (ratR.mul t t)) := by
  have s := r_small t
  unfold gs
  cases Nat.decLt i M with
  | isTrue g => rw [if_pos g]; exact s
  | isFalse g =>
    rw [if_neg g]
    cases Nat.decEq i M with
    | isTrue g => 
      rw [if_pos g]
      refine ratO.le_trans _ _ _ (UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h) ?_) s
      show ratR.add (ratR.add ratR.one (ratR.neg (rr t).1)) (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.neg (cp (rr t) M).1)))) = _
      lib_ring
    | isFalse g =>
      rw [if_neg g]
      refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (sq0 t) (sq0 t)) ?_
      show ratR.add _ (ratR.neg (ratR.add ratR.one (ratR.neg ratR.one))) = _
      lib_ring

/-- **a spread flux** -/
theorem flux (t : Q) (ht : nn t) (H : Nat) (hH : ratO.le ratR.one (ratR.mul (cN ratR (H + 1)) t)) :
    ∃ M, Pp (fs (rr t) M) ((H + 1) + (H + 1)) = I1 ∧ (∀ i, nq (fs (rr t) M i) = ratR.one) ∧
      ∀ i, ratO.le (ratR.add ratR.one (ratR.neg (gs (rr t) M i).1)) (ratR.add (ratR.mul t t) (ratR.mul t t)) := by
  obtain ⟨M, hM, h⟩ := rot_cross t ht H hH
  exact ⟨M, fs_prod _ (rr_un t) M _ hM, un_fs _ (rr_un t) M, gs_def t M h⟩

end TorLink

#print axioms TorLink.tor
#print axioms TorLink.fs_prod
#print axioms TorLink.gs_def
#print axioms TorLink.flux
