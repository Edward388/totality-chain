/-
  ns/Basis2DT.lean — T37 goal G795cnB2-c5 (ii) (the steps stay two-dimensional): every combination
  sfield (bE2 H) c n of the two-dimensional basis of ns/Basis2D is two-dimensional (ns/Plane2DS.TwoD) when all
  modes of H lie in the plane h_3 = 0, with explicit stream coefficients:
      wv h k-perp c = sperp k (c at h, -conj c at -h, 0 elsewhere).
    qI0, csc_zero, kvec_sp, kvec_sp_neg      k-perp as sperp at h and -h
    psiW, wv_sp                              one basis field
    psiE, bE2_sp                             the basis fields
    sp_lin, psiS, sfield_sp                  combinations
    psiE_off, psiS_off, sfield_twoD          off the plane; the statement
  Lean 4 core plus ns/Basis2D, ns/Plane2DS. Proofs by hand.
-/
import ns.Basis2D
import ns.Plane2DS

namespace Basis2DT
open LibRat LibRing LibInt GalerkinQ DualSum CrossBasis TriZero HalfE Basis2D Triad2D Plane2DS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem qI0 : qI 0 = ratR.zero := rfl

theorem csc_zero (c : Cx) : csc (qI 0) c = cz := by
  rw [qI0]
  have e1 : M ratR.zero c.re = ratR.zero := by lib_ring
  have e2 : M ratR.zero c.im = ratR.zero := by lib_ring
  show (⟨M ratR.zero c.re, M ratR.zero c.im⟩ : Cx) = ⟨ratR.zero, ratR.zero⟩
  rw [e1, e2]

/-- **k-perp at h.** -/
theorem kvec_sp (h : K3) (c : Cx) : kvec (spK h) c = sperp h c := by
  show (⟨csc (qI (-h.2.1)) c, csc (qI h.1) c, csc (qI 0) c⟩ : V) = ⟨csc (negQ (qI h.2.1)) c, csc (qI h.1) c, cz⟩
  rw [← CrossBasis.qI_neg h.2.1, csc_zero c]

/-- -conj c. -/
def nconj (c : Cx) : Cx := ⟨N c.re, c.im⟩

/-- **k-perp at -h, with -conj c.** -/
theorem kvec_sp_neg (h : K3) (c : Cx) : kvec (spK h) (conj c) = sperp (kneg h) (nconj c) := by
  have n1 : qI (-h.2.1) = N (qI h.2.1) := (CrossBasis.qI_neg h.2.1).symm
  have n2 : qI (-h.1) = N (qI h.1) := (CrossBasis.qI_neg h.1).symm
  show (⟨csc (qI (-h.2.1)) (conj c), csc (qI h.1) (conj c), csc (qI 0) (conj c)⟩ : V)
    = ⟨csc (negQ (qI (-h.2.1))) (nconj c), csc (qI (-h.1)) (nconj c), cz⟩
  rw [csc_zero (conj c), n1, n2]
  exact CNZero.v_ext _ _
    (show M (N (qI h.2.1)) c.re = M (N (N (qI h.2.1))) (N c.re) by lib_ring)
    (show M (N (qI h.2.1)) (N c.im) = M (N (N (qI h.2.1))) c.im by lib_ring)
    (show M (qI h.1) c.re = M (N (qI h.1)) (N c.re) by lib_ring)
    (show M (qI h.1) (N c.im) = M (N (qI h.1)) c.im by lib_ring)
    rfl rfl

/-- The stream coefficient of one basis field. -/
def psiW (h : K3) (c : Cx) (k : K3) : Cx :=
  if k = h then c else if k = kneg h then nconj c else cz

/-- **One basis field is sperp k (psiW h c k).** -/
theorem wv_sp (h : K3) (c : Cx) (k : K3) (hh : h = kneg h → False) : wv h (spK h) c k = sperp k (psiW h c k) := by
  cases decEq k h with
  | isTrue p =>
    rw [p]
    unfold wv psiW
    rw [ite_eq_left (rfl : h = h), ite_eq_left (rfl : h = h)]
    exact kvec_sp h c
  | isFalse p1 =>
    cases decEq k (kneg h) with
    | isTrue p2 =>
      have p1' : ¬ kneg h = h := fun e' => hh e'.symm
      rw [p2]
      unfold wv psiW
      rw [ite_eq_right p1', ite_eq_left (rfl : kneg h = kneg h), ite_eq_right p1', ite_eq_left (rfl : kneg h = kneg h)]
      exact kvec_sp_neg h c
    | isFalse p2 =>
      unfold wv psiW
      rw [ite_eq_right p1, ite_eq_right p2, ite_eq_right p1, ite_eq_right p2]
      exact (sperp_cz k).symm

/-- The stream coefficients of the basis fields. -/
def psiE : List K3 → Nat → K3 → Cx
  | [], _ => fun _ => cz
  | h :: _, 0 => psiW h c1
  | h :: _, 1 => psiW h ci
  | _ :: t, n + 2 => psiE t n

theorem bE2_sp : ∀ (H : List K3), (∀ h, h ∈ H → h = kneg h → False) →
    ∀ (i : Nat) (k : K3), bE2 H i k = sperp k (psiE H i k)
  | [], _, _, k => (sperp_cz k).symm
  | h :: _, hH, 0, k => wv_sp h c1 k (hH h (List.Mem.head _))
  | h :: _, hH, 1, k => wv_sp h ci k (hH h (List.Mem.head _))
  | _ :: t, hH, n + 2, k => bE2_sp t (fun h' hm => hH h' (List.Mem.tail _ hm)) n k

/-- **sperp is linear.** -/
theorem sp_lin (k : K3) (r : Q) (a b : Cx) : vadd (sperp k a) (vsc r (sperp k b)) = sperp k (cadd a (csc r b)) :=
  CNZero.v_ext _ _
    (show A (M (N (qI k.2.1)) a.re) (M r (M (N (qI k.2.1)) b.re)) = M (N (qI k.2.1)) (A a.re (M r b.re)) by lib_ring)
    (show A (M (N (qI k.2.1)) a.im) (M r (M (N (qI k.2.1)) b.im)) = M (N (qI k.2.1)) (A a.im (M r b.im)) by lib_ring)
    (show A (M (qI k.1) a.re) (M r (M (qI k.1) b.re)) = M (qI k.1) (A a.re (M r b.re)) by lib_ring)
    (show A (M (qI k.1) a.im) (M r (M (qI k.1) b.im)) = M (qI k.1) (A a.im (M r b.im)) by lib_ring)
    (show A ratR.zero (M r ratR.zero) = ratR.zero by lib_ring)
    (show A ratR.zero (M r ratR.zero) = ratR.zero by lib_ring)

/-- The stream coefficients of a combination. -/
def psiS (H : List K3) (c : Nat → Q) : Nat → K3 → Cx
  | 0 => fun _ => cz
  | n + 1 => fun k => cadd (psiS H c n k) (csc (c n) (psiE H n k))

theorem sfield_sp (H : List K3) (hH : ∀ h, h ∈ H → h = kneg h → False) (c : Nat → Q) :
    ∀ (n : Nat) (k : K3), sfield (bE2 H) c n k = sperp k (psiS H c n k)
  | 0, k => (sperp_cz k).symm
  | n + 1, k => by
    show vadd (sfield (bE2 H) c n k) (vsc (c n) (bE2 H n k)) = sperp k (cadd (psiS H c n k) (csc (c n) (psiE H n k)))
    rw [sfield_sp H hH c n k, bE2_sp H hH n k]
    exact sp_lin k (c n) _ _

/-- **Off the plane the stream coefficients vanish.** -/
theorem psiW_off (h : K3) (c : Cx) (k : K3) (hh : h.2.2 = 0) (hk : k.2.2 ≠ 0) : psiW h c k = cz := by
  cases decEq k h with
  | isTrue p => exact False.elim (hk (by rw [p]; exact hh))
  | isFalse p1 =>
    cases decEq k (kneg h) with
    | isTrue p2 =>
      exact False.elim (hk (by
        rw [p2]
        show -h.2.2 = 0
        rw [hh]
        all_goals rfl))
    | isFalse p2 =>
      unfold psiW
      rw [ite_eq_right p1, ite_eq_right p2]

theorem psiE_off : ∀ (H : List K3), (∀ h, h ∈ H → h.2.2 = 0) →
    ∀ (i : Nat) (k : K3), k.2.2 ≠ 0 → psiE H i k = cz
  | [], _, _, _, _ => rfl
  | h :: _, hH, 0, k, hk => psiW_off h c1 k (hH h (List.Mem.head _)) hk
  | h :: _, hH, 1, k, hk => psiW_off h ci k (hH h (List.Mem.head _)) hk
  | _ :: t, hH, n + 2, k, hk => psiE_off t (fun h' hm => hH h' (List.Mem.tail _ hm)) n k hk

theorem psiS_off (H : List K3) (hH : ∀ h, h ∈ H → h.2.2 = 0) (c : Nat → Q) (k : K3) (hk : k.2.2 ≠ 0) :
    ∀ n : Nat, psiS H c n k = cz
  | 0 => rfl
  | n + 1 => by
    show cadd (psiS H c n k) (csc (c n) (psiE H n k)) = cz
    rw [psiS_off H hH c k hk n, psiE_off H hH n k hk]
    have e : A ratR.zero (M (c n) ratR.zero) = ratR.zero := by lib_ring
    show (⟨A ratR.zero (M (c n) ratR.zero), A ratR.zero (M (c n) ratR.zero)⟩ : Cx) = ⟨ratR.zero, ratR.zero⟩
    rw [e]

/-- **Every combination of the two-dimensional basis is two-dimensional.** -/
theorem sfield_twoD (H : List K3) (hH : ∀ h, h ∈ H → h = kneg h → False) (hP : ∀ h, h ∈ H → h.2.2 = 0)
    (c : Nat → Q) (n : Nat) : TwoD (sfield (bE2 H) c n) (psiS H c n) :=
  fun q => ⟨sfield_sp H hH c n q, fun hq => psiS_off H hP c q hq n⟩

end Basis2DT

#print axioms Basis2DT.qI0
#print axioms Basis2DT.csc_zero
#print axioms Basis2DT.kvec_sp
#print axioms Basis2DT.kvec_sp_neg
#print axioms Basis2DT.wv_sp
#print axioms Basis2DT.bE2_sp
#print axioms Basis2DT.sp_lin
#print axioms Basis2DT.sfield_sp
#print axioms Basis2DT.psiW_off
#print axioms Basis2DT.psiE_off
#print axioms Basis2DT.psiS_off
#print axioms Basis2DT.sfield_twoD
