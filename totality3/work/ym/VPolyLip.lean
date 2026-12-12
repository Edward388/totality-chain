/-
  ym/VPolyLip — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L2): a Lipschitz bound for list polynomials,
  used to replace the tight atoms ζ (w = q^{2a}) and η (y = q^{2xo+1}) by their binomial lower ends.
  With evL z [c₀, c₁, …] = c₀ + z·(c₁ + z·(…)) and termwise bounds |c_k| ≤ m_k (AbsLe):
      ev_abs   0 ≤ z ≤ Zm  ⇒  |evL z p| ≤ evL Zm m,  0 ≤ evL Zm m
      lip      0 ≤ z₀ ≤ z ≤ Zm  ⇒  |evL z p − evL z₀ p| ≤ (z − z₀)·Db Zm m,
               Db Zm [] = 0,  Db Zm (m₀ :: r) = evL Zm r + Zm·Db Zm r
  Lean 4 core only, no axioms.
-/
import ym.VPairRem
import ym.VDecK
import ym.VThetaErr

namespace VPolyLip

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- c₀ + z·(c₁ + z·(…)) -/
def evL (z : R) : List R → R
  | [] => K.zero
  | c :: r => K.add c (K.mul z (evL z r))

/-- termwise |c_k| ≤ m_k (and 0 ≤ m_k) -/
def AbsLe : List R → List R → Prop
  | [], rm => match rm with
    | [] => True
    | _ :: _ => False
  | c :: r, rm => match rm with
    | [] => False
    | m :: rm' => (O.le K.zero m ∧ O.le (K.neg m) c ∧ O.le c m) ∧ AbsLe r rm'

/-- the Lipschitz weight -/
def Db (Zm : R) : List R → R
  | [] => K.zero
  | _ :: r => K.add (evL K Zm r) (K.mul Zm (Db Zm r))

theorem abs_congr (D D' T T' : R) (hD : D = D') (hT : T = T')
    (h : O.le (K.neg T') D' ∧ O.le D' T') : O.le (K.neg T) D ∧ O.le D T := by
  rw [hD, hT]; exact h

theorem ev_abs (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Zm z : R) (hz0 : O.le K.zero z) (hz : O.le z Zm) :
    ∀ p m, AbsLe K O p m →
      (O.le (K.neg (evL K Zm m)) (evL K z p) ∧ O.le (evL K z p) (evL K Zm m)) ∧ O.le K.zero (evL K Zm m)
  | [], [], _ => by
    have e0 : K.neg (evL K Zm []) = K.zero := by show K.neg K.zero = K.zero; lib_ring
    have e1 : evL K z [] = K.zero := rfl
    have e2 : evL K Zm [] = K.zero := rfl
    rw [e0, e1, e2]
    exact ⟨⟨O.le_refl _, O.le_refl _⟩, O.le_refl _⟩
  | [], _ :: _, h => (h : False).elim
  | c :: r, [], h => (h : False).elim
  | c :: r, m :: rm, h => by
    have h' : (O.le K.zero m ∧ O.le (K.neg m) c ∧ O.le c m) ∧ AbsLe K O r rm := h
    have ih := ev_abs h1 h10 Zm z hz0 hz r rm h'.2
    have Zm0 : O.le K.zero Zm := O.le_trans _ _ _ hz0 hz
    have zb : O.le (K.neg Zm) z ∧ O.le z Zm :=
      ⟨O.le_trans _ _ _ (VThetaErr.neg_le K O _ _ Zm0) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) hz0), hz⟩
    have sc := VPairRem.abs_scale K O h1 h10 _ _ _ _ ih.1 zb
    have s := VPairRem.add_abs K O _ _ _ _ ⟨h'.1.2.1, h'.1.2.2⟩ sc
    exact ⟨s, VDecK.nn_add K O _ _ h'.1.1 (O.mul_nonneg _ _ Zm0 ih.2)⟩

theorem lip (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Zm z0 z : R) (hz00 : O.le K.zero z0) (hz0z : O.le z0 z)
    (hz : O.le z Zm) : ∀ p m, AbsLe K O p m →
      O.le (K.neg (K.mul (K.add z (K.neg z0)) (Db K Zm m))) (K.add (evL K z p) (K.neg (evL K z0 p)))
      ∧ O.le (K.add (evL K z p) (K.neg (evL K z0 p))) (K.mul (K.add z (K.neg z0)) (Db K Zm m))
  | [], [], _ => by
    have e : K.add (evL K z []) (K.neg (evL K z0 [])) = K.zero := by show K.add K.zero (K.neg K.zero) = K.zero; lib_ring
    have e' : K.mul (K.add z (K.neg z0)) (Db K Zm []) = K.zero := by show K.mul (K.add z (K.neg z0)) K.zero = K.zero; lib_ring
    rw [e, e']
    exact ⟨R2aAbs.leq K O _ _ (by lib_ring), O.le_refl _⟩
  | [], _ :: _, h => (h : False).elim
  | c :: r, [], h => (h : False).elim
  | c :: r, m :: rm, h => by
    have h' : (O.le K.zero m ∧ O.le (K.neg m) c ∧ O.le c m) ∧ AbsLe K O r rm := h
    have z0z := O.le_trans _ _ _ hz00 hz0z
    have ea := ev_abs K O h1 h10 Zm z z0z hz r rm h'.2
    have d0 := VHPart.le_sub K O z z0 hz0z
    have db : O.le (K.neg (K.add z (K.neg z0))) (K.add z (K.neg z0)) ∧ O.le (K.add z (K.neg z0)) (K.add z (K.neg z0)) :=
      ⟨O.le_trans _ _ _ (VThetaErr.neg_le K O _ _ d0) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) d0), O.le_refl _⟩
    have p1 := VPairRem.abs_scale K O h1 h10 _ _ _ _ ea.1 db
    have Zm0 : O.le K.zero Zm := O.le_trans _ _ _ z0z hz
    have zb : O.le (K.neg Zm) z0 ∧ O.le z0 Zm :=
      ⟨O.le_trans _ _ _ (VThetaErr.neg_le K O _ _ Zm0) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) hz00),
        O.le_trans _ _ _ hz0z hz⟩
    have p2 := VPairRem.abs_scale K O h1 h10 _ _ _ _ (lip h1 h10 Zm z0 z hz00 hz0z hz r rm h'.2) zb
    have s := VPairRem.add_abs K O _ _ _ _ p1 p2
    refine abs_congr K O _ _ _ _ ?_ ?_ s
    · show K.add (K.add c (K.mul z (evL K z r))) (K.neg (K.add c (K.mul z0 (evL K z0 r)))) = _
      generalize evL K z r = e
      generalize evL K z0 r = e0
      lib_ring
    · show K.mul (K.add z (K.neg z0)) (K.add (evL K Zm rm) (K.mul Zm (Db K Zm rm))) = _
      generalize evL K Zm rm = E
      generalize Db K Zm rm = D
      lib_ring

end VPolyLip

#print axioms VPolyLip.abs_congr
#print axioms VPolyLip.ev_abs
#print axioms VPolyLip.lip
