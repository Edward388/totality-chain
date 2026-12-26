/-
  lib/acc/AccIrrQ.lean — T46 shared library (window-5 request IrrExists, step P1): the class map into k[y]/(G) is a ring
  homomorphism, divisibility by a monic G is vanishing of the class, Euclid's lemma for an irreducible monic G, and a
  monic divisor of positive degree of an irreducible monic G is G up to a unit (G divides it back).
    qred_add, qred_mul, qred_pw      the class map respects +, *, powers
    dv_of_qred, qred_of_dv           Dv G x  iff  the class of x is zero
    deg_lt                           (b ++ [c]) * (a ++ [1]) = y, c nonzero  =>  |a| + |b| < |y|
    euclid                           G irreducible, G | x y  =>  G | x or G | y
    irr_back                         G = h ++ [1] irreducible, g ++ [1] divides it, 1 <= |g|  =>  G divides g ++ [1]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFFPoly

namespace LibAccIrrQ
open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl trim cz)
open Found.Mot58 (addR scal mulR coef_scal mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open ResEuclid (FieldT topNZ topNZ_none topNZ_some mk_nil_ext)
open PolQuot (Gm red red_len red_short QT qred qRing qred_eq red_cg red_spec cg_add cg_mul cg_neg cg_trans cg_of_eq cg_symm
  cg_refl coef_len)

section
variable {R : Type} (K : CRing R) (F : FieldT K)

/-- divisibility in k[x]. -/
def Dv (a b : PolT K F.Z) : Prop := Exists fun c : PolT K F.Z => b = (polRing K F.Z).mul a c

theorem dv_refl (a : PolT K F.Z) : Dv K F a a := ⟨(polRing K F.Z).one, by
  show a = (polRing K F.Z).mul a (polRing K F.Z).one; generalize a = u; lib_ring⟩

theorem dv_trans (a b c : PolT K F.Z) (h1 : Dv K F a b) (h2 : Dv K F b c) : Dv K F a c := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨(polRing K F.Z).mul u v, ?_⟩
  rw [hv, hu]; lib_ring

theorem dv_mul_r (a b c : PolT K F.Z) (h : Dv K F a b) : Dv K F a ((polRing K F.Z).mul b c) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(polRing K F.Z).mul u c, ?_⟩
  rw [hu]; lib_ring

theorem dv_mul_l (a b c : PolT K F.Z) (h : Dv K F a c) : Dv K F a ((polRing K F.Z).mul b c) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(polRing K F.Z).mul b u, ?_⟩
  rw [hu]; lib_ring

theorem dv_mul_mul (a b c d : PolT K F.Z) (h1 : Dv K F a c) (h2 : Dv K F b d) :
    Dv K F ((polRing K F.Z).mul a b) ((polRing K F.Z).mul c d) := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨(polRing K F.Z).mul u v, ?_⟩
  rw [hu, hv]; lib_ring

variable (h : List R)

theorem qred_add (x y : PolT K F.Z) :
    qred K F h ((polRing K F.Z).add x y) = (qRing K F h).add (qred K F h x) (qred K F h y) :=
  qred_eq K F h _ _ (cg_symm _ _ _ _ (cg_add _ _ _ _ _ _ (red_cg K F h x) (red_cg K F h y)))

theorem qred_mul (x y : PolT K F.Z) :
    qred K F h ((polRing K F.Z).mul x y) = (qRing K F h).mul (qred K F h x) (qred K F h y) :=
  qred_eq K F h _ _ (cg_symm _ _ _ _ (cg_mul _ _ _ _ _ _ (red_cg K F h x) (red_cg K F h y)))

theorem qred_neg (x : PolT K F.Z) :
    qred K F h ((polRing K F.Z).neg x) = (qRing K F h).neg (qred K F h x) :=
  qred_eq K F h _ _ (cg_symm _ _ _ _ (cg_neg _ _ _ _ (red_cg K F h x)))

theorem qred_pw (x : PolT K F.Z) : ∀ n, qred K F h (pw (polRing K F.Z) x n) = pw (qRing K F h) (qred K F h x) n
  | 0 => rfl
  | n + 1 => by
    show qred K F h ((polRing K F.Z).mul (pw (polRing K F.Z) x n) x)
      = (qRing K F h).mul (pw (qRing K F h) (qred K F h x) n) (qred K F h x)
    rw [qred_mul, qred_pw x n]

theorem red_zero : red K F h (polRing K F.Z).zero = (polRing K F.Z).zero :=
  red_short K F h _ (Nat.zero_le _)

theorem dv_of_qred (x : PolT K F.Z) (hx : qred K F h x = (qRing K F h).zero) : Dv K F (Gm K F h) x := by
  have e := red_spec K F h x
  have hr : red K F h x = (polRing K F.Z).zero := (congrArg Subtype.val hx).trans (red_zero K F h)
  rw [hr] at e
  refine ⟨mk K F.Z (MonicDiv.divM K h x.1).1, e.trans ?_⟩
  generalize mk K F.Z (MonicDiv.divM K h x.1).1 = q
  generalize Gm K F h = G
  lib_ring

theorem qred_of_dv (x : PolT K F.Z) (hx : Dv K F (Gm K F h) x) : qred K F h x = (qRing K F h).zero := by
  obtain ⟨c, hc⟩ := hx
  refine qred_eq K F h _ _ ⟨c, ?_⟩
  rw [hc]
  generalize Gm K F h = G
  lib_ring

/-- **Euclid's lemma** for an irreducible monic modulus. -/
theorem euclid (hI : ResField.Irr K F h) (x y : PolT K F.Z) (hxy : Dv K F (Gm K F h) ((polRing K F.Z).mul x y)) :
    Dv K F (Gm K F h) x ∨ Dv K F (Gm K F h) y := by
  have h0 := qred_of_dv K F h _ hxy
  rw [qred_mul] at h0
  cases LibAccFFPoly.nozd_of_field (qRing K F h) (ResField.resField K F h hI) _ _ h0 with
  | inl e => exact Or.inl (dv_of_qred K F h x e)
  | inr e => exact Or.inr (dv_of_qred K F h y e)

end

section
variable {R : Type} (K : CRing R) (F : FieldT K)

/-- **degree of a product with a monic factor**: if y = w * (a ++ [1]) and w has top coefficient at index |b|, then
|a| + |b| < |y|. -/
theorem deg_lt (a : List R) (w y : PolT K F.Z) (hy : (polRing K F.Z).mul w (Gm K F a) = y) (bc : List R × R)
    (hw : topNZ K F w.1 = some bc) : a.length + bc.1.length < y.1.length := by
  have hS := topNZ_some K F w.1 bc hw
  have e1 : Ext K y.1 (mulR K (bc.1 ++ [bc.2]) (a ++ [K.one])) := by
    rw [← hy]
    exact ext_trans K _ _ _ (ext_mk K F.Z _)
      (ext_trans K _ _ _ (mul_congr_r K _ _ (ext_mk K F.Z (a ++ [K.one])) w.1)
        (mul_congr_l K (a ++ [K.one]) w.1 _ hS.2.1))
  cases Nat.lt_or_ge (a.length + bc.1.length) y.1.length with
  | inl hl => exact hl
  | inr hg =>
    have t := e1 (a.length + bc.1.length)
    rw [ResField.coef_topg K a K.one bc.2 bc.1, coef_len K y.1 _ hg] at t
    have c0 : bc.2 = K.zero := by
      have t2 : K.mul bc.2 K.one = bc.2 := by generalize bc.2 = u; lib_ring
      exact t2.symm.trans t.symm
    have c1 : F.Z.isZ bc.2 = true := by rw [c0]; exact F.Z.zero
    have c2 := hS.1
    rw [c1] at c2
    exact nomatch c2

theorem zero_ne_one (h10 : F.Z.isZ K.one = false) : (polRing K F.Z).zero ≠ (polRing K F.Z).one := fun e => by
  have t := congrArg (fun y : PolT K F.Z => coef K y.1 0) e
  have t2 : coef K (mk K F.Z [K.one]).1 0 = K.one := ext_mk K F.Z [K.one] 0
  have e1 : K.zero = K.one := t.trans t2
  have c1 : F.Z.isZ K.one = true := by rw [← e1]; exact F.Z.zero
  rw [c1] at h10
  exact nomatch h10

theorem len_one : ((polRing K F.Z).one).1.length ≤ 1 := PolQuot.len_trim F.Z.isZ [K.one]

/-- a monic polynomial of positive degree is not a unit. -/
theorem monic_not_unit (h10 : F.Z.isZ K.one = false) (g : List R) (hg : 1 ≤ g.length) (w : PolT K F.Z)
    (hw : (polRing K F.Z).mul (Gm K F g) w = (polRing K F.Z).one) : False := by
  cases e : topNZ K F w.1 with
  | none =>
    have w0 : w = (polRing K F.Z).zero := (mk_val K F.Z w).symm.trans (mk_nil_ext K F w.1 (topNZ_none K F w.1 e))
    rw [w0] at hw
    have z : (polRing K F.Z).mul (Gm K F g) (polRing K F.Z).zero = (polRing K F.Z).zero := by
      generalize Gm K F g = G; lib_ring
    rw [z] at hw
    exact zero_ne_one K F h10 hw
  | some bc =>
    have hy : (polRing K F.Z).mul w (Gm K F g) = (polRing K F.Z).one := by
      rw [← hw]; generalize Gm K F g = G; lib_ring
    have t := deg_lt K F g w _ hy bc e
    have t2 := Nat.lt_of_lt_of_le t (len_one K F)
    exact absurd (Nat.le_trans hg (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt_succ t2))) (Nat.lt_irrefl 0 ∘ Nat.lt_of_lt_of_le (Nat.zero_lt_one))

/-- **a monic divisor of positive degree of an irreducible monic G is divisible by G**. -/
theorem irr_back (h10 : F.Z.isZ K.one = false) (h g : List R) (hI : ResField.Irr K F h) (hg : 1 ≤ g.length)
    (hd : Dv K F (Gm K F g) (Gm K F h)) : Dv K F (Gm K F h) (Gm K F g) := by
  obtain ⟨c, hc⟩ := hd
  cases hI (Gm K F g) c hc.symm with
  | inl hu =>
    obtain ⟨w, hw⟩ := hu
    exact (monic_not_unit K F h10 g hg w hw).elim
  | inr hu =>
    obtain ⟨w, hw⟩ := hu
    refine ⟨w, ?_⟩
    rw [hc]
    generalize Gm K F g = G
    calc G = (polRing K F.Z).mul G (polRing K F.Z).one := by lib_ring
      _ = (polRing K F.Z).mul G ((polRing K F.Z).mul c w) := by rw [hw]
      _ = (polRing K F.Z).mul ((polRing K F.Z).mul G c) w := by lib_ring

end

end LibAccIrrQ

#print axioms LibAccIrrQ.dv_refl
#print axioms LibAccIrrQ.dv_trans
#print axioms LibAccIrrQ.dv_mul_r
#print axioms LibAccIrrQ.dv_mul_l
#print axioms LibAccIrrQ.dv_mul_mul
#print axioms LibAccIrrQ.qred_add
#print axioms LibAccIrrQ.qred_mul
#print axioms LibAccIrrQ.qred_neg
#print axioms LibAccIrrQ.qred_pw
#print axioms LibAccIrrQ.red_zero
#print axioms LibAccIrrQ.dv_of_qred
#print axioms LibAccIrrQ.qred_of_dv
#print axioms LibAccIrrQ.euclid
#print axioms LibAccIrrQ.deg_lt
#print axioms LibAccIrrQ.zero_ne_one
#print axioms LibAccIrrQ.len_one
#print axioms LibAccIrrQ.monic_not_unit
#print axioms LibAccIrrQ.irr_back
