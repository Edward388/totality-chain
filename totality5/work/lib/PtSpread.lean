/-
  lib/PtSpread.lean — T46 shared library: composition with x^p as spreading of coefficients. For p = p1 + 1:
    sprd l              a_0, 0^p1, a_1, 0^p1, …     (p1 zeros after each coefficient)
    emb_zeros           emb (0^n ++ q) = x^n · emb q
    compT_pwX           g(x^p) = emb (sprd g)
    cf_zeros_app        coefficient p1 + n of 0^p1 ++ q is coefficient n of q
    cf_sprd_mul         coefficient p·i of sprd l is coefficient i of l
    cf_sprd_off         coefficient p·i + r + 1 (r < p1) of sprd l is 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ZpRing

namespace LibPtSpread
open DetChain LibRing LibPoly LibSylvRes LibPolyCRing LibPolyEv LibPtComp LibPtFactor LibEulerCrit

variable {R : Type} [DecidableEq R] (K : CRing R) (p1 : Nat)

/-- Spread the coefficients: p1 zeros after each one. -/
def sprd : List R → List R
  | [] => []
  | a :: l => a :: (zeros K p1 ++ sprd l)

theorem emb_zeros (q : List R) : ∀ n : Nat, emb K (zeros K n ++ q) = (polyR K).mul (pw (polyR K) (Xp K) n) (emb K q)
  | 0 => by show emb K q = (polyR K).mul (polyR K).one (emb K q); generalize emb K q = u; lib_ring
  | n + 1 => by
    show emb K (K.zero :: (zeros K n ++ q)) = (polyR K).mul ((polyR K).mul (pw (polyR K) (Xp K) n) (Xp K)) (emb K q)
    rw [LibPolyCRingDemo.emb_cons0, emb_zeros q n]
    generalize pw (polyR K) (Xp K) n = u; generalize emb K q = v; generalize Xp K = w; lib_ring

/-- **g(x^p) = emb (sprd g).** -/
theorem compT_pwX : ∀ l : List R, compT K (pw (polyR K) (Xp K) (p1 + 1)) (emb K l) = emb K (sprd K p1 l)
  | [] => rfl
  | a :: l => by
    rw [LibPtCompMonic.compT_cons, compT_pwX l]
    show _ = emb K (a :: (zeros K p1 ++ sprd K p1 l))
    rw [emb_cons, emb_zeros]
    show _ = (polyR K).add (Cp K a) ((polyR K).mul (Xp K) ((polyR K).mul (pw (polyR K) (Xp K) p1) (emb K (sprd K p1 l))))
    show (polyR K).add (Cp K a) ((polyR K).mul ((polyR K).mul (pw (polyR K) (Xp K) p1) (Xp K)) (emb K (sprd K p1 l))) = _
    generalize pw (polyR K) (Xp K) p1 = u; generalize emb K (sprd K p1 l) = v; generalize Xp K = w; lib_ring

omit [DecidableEq R] in
theorem cf_zeros_app (q : List R) (n : Nat) : ∀ m : Nat, cf K (zeros K m ++ q) (m + n) = cf K q n
  | 0 => by rw [Nat.zero_add]; rfl
  | m + 1 => by
    rw [show m + 1 + n = (m + n) + 1 by lib_nat]
    exact cf_zeros_app q n m

omit [DecidableEq R] in
theorem cf_zeros_lt (q : List R) : ∀ (m r : Nat), r < m → cf K (zeros K m ++ q) r = K.zero
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | m + 1, r + 1, h => cf_zeros_lt q m r (Nat.lt_of_succ_lt_succ h)

omit [DecidableEq R] in
theorem cf_sprd_mul : ∀ (l : List R) (i : Nat), cf K (sprd K p1 l) ((p1 + 1) * i) = cf K l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by
    rw [show (p1 + 1) * (i + 1) = (p1 + (p1 + 1) * i) + 1 by lib_nat]
    show cf K (zeros K p1 ++ sprd K p1 l) (p1 + (p1 + 1) * i) = cf K l i
    rw [cf_zeros_app, cf_sprd_mul l i]

omit [DecidableEq R] in
theorem cf_sprd_off : ∀ (l : List R) (i r : Nat), r < p1 → cf K (sprd K p1 l) ((p1 + 1) * i + r + 1) = K.zero
  | [], _, _, _ => rfl
  | a :: l, 0, r, h => by
    rw [show (p1 + 1) * 0 + r + 1 = r + 1 by lib_nat]
    exact cf_zeros_lt K (sprd K p1 l) p1 r h
  | a :: l, i + 1, r, h => by
    rw [show (p1 + 1) * (i + 1) + r + 1 = (p1 + ((p1 + 1) * i + r + 1)) + 1 by lib_nat]
    show cf K (zeros K p1 ++ sprd K p1 l) (p1 + ((p1 + 1) * i + r + 1)) = K.zero
    rw [cf_zeros_app]; exact cf_sprd_off l i r h

end LibPtSpread

#print axioms LibPtSpread.emb_zeros
#print axioms LibPtSpread.compT_pwX
#print axioms LibPtSpread.cf_zeros_app
#print axioms LibPtSpread.cf_zeros_lt
#print axioms LibPtSpread.cf_sprd_mul
#print axioms LibPtSpread.cf_sprd_off
