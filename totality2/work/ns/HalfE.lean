/-
  ns/HalfE.lean — T37 goal NS-CN1c-9e4j (3b) (the basis on the half box): for a list H of modes, the fields
    E_{4j + r} = w_r(H_j),   w(h, e, c)(k) = c e at k = h,  conj(c) e at k = -h,  0 elsewhere,
  with e = e1(h) = h × auxA(h) (r = 0, 1) or e2(h) = h × e1(h) (r = 2, 3) and c = 1 (r even) or i (r odd).
  Every E_i is divergence free (h · e = 0), real when no h in H equals -h, and zero off the box when H lies in
  the box; with ns/SfieldLin this gives the hypotheses hdiv, hR and hs of ns/GridStepE.cn_step for s(c).
    kneg_kneg, conj_conj, kdot_vz, vconj_vz   small facts
    wv, div_wv, conj_wv, off_wv               one pair of modes
    bE, bE_div, bE_conj, bE_off               the basis
    sfield_off, hdiv_bE, hR_bE, hs_bE         the hypotheses of cn_step
  Lean 4 core plus ns/SfieldLin, ns/HalfBasis, ns/CrossBasis, ns/TriZero. Proofs by hand.
-/
import ns.SfieldLin
import ns.HalfBasis
import ns.CrossBasis
import ns.TriZero

namespace HalfE
open LibRat LibRing LibInt GalerkinQ DualSum CrossBasis TriZero

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem kneg_kneg (k : K3) : kneg (kneg k) = k := by
  apply k_ext
  · show -(-k.1) = k.1; lib_int
  · show -(-k.2.1) = k.2.1; lib_int
  · show -(-k.2.2) = k.2.2; lib_int

theorem conj_conj (c : Cx) : conj (conj c) = c := by
  have e : N (N c.im) = c.im := by lib_ring
  show (⟨c.re, N (N c.im)⟩ : Cx) = ⟨c.re, c.im⟩
  rw [e]

theorem kdot_vz (k : K3) : kdot k vz = cz := by
  have e : A (A (M (qI k.1) ratR.zero) (M (qI k.2.1) ratR.zero)) (M (qI k.2.2) ratR.zero) = ratR.zero := by lib_ring
  show (⟨A (A (M (qI k.1) ratR.zero) (M (qI k.2.1) ratR.zero)) (M (qI k.2.2) ratR.zero),
      A (A (M (qI k.1) ratR.zero) (M (qI k.2.1) ratR.zero)) (M (qI k.2.2) ratR.zero)⟩ : Cx) = ⟨ratR.zero, ratR.zero⟩
  rw [e]

theorem vconj_vz : vconj vz = vz := by
  have e : N ratR.zero = ratR.zero := by lib_ring
  show (⟨⟨ratR.zero, N ratR.zero⟩, ⟨ratR.zero, N ratR.zero⟩, ⟨ratR.zero, N ratR.zero⟩⟩ : V)
    = ⟨⟨ratR.zero, ratR.zero⟩, ⟨ratR.zero, ratR.zero⟩, ⟨ratR.zero, ratR.zero⟩⟩
  rw [e]

/-- The pair of modes h, -h along e with coefficient c (and conj c at -h). -/
def wv (h e : K3) (c : Cx) (k : K3) : V :=
  if k = h then kvec e c else if k = kneg h then kvec e (conj c) else vz

theorem div_wv (h e : K3) (c : Cx) (k : K3) (hd : dot3 h e = 0) : kdot k (wv h e c k) = cz := by
  cases decEq k h with
  | isTrue p =>
    rw [p]
    unfold wv
    rw [ite_eq_left (rfl : h = h)]
    exact div_kvec h e c hd
  | isFalse p1 =>
    cases decEq k (kneg h) with
    | isTrue p2 =>
      have p1' : ¬ kneg h = h := fun e' => p1 (p2.trans e')
      rw [p2]
      unfold wv
      rw [ite_eq_right p1', ite_eq_left (rfl : kneg h = kneg h)]
      exact div_neg h e (conj c) hd
    | isFalse p2 =>
      unfold wv
      rw [ite_eq_right p1, ite_eq_right p2]
      exact kdot_vz k

theorem conj_wv (h e : K3) (c : Cx) (k : K3) (hh : h = kneg h → False) :
    vconj (wv h e c k) = wv h e c (kneg k) := by
  cases decEq k h with
  | isTrue p =>
    have q : ¬ kneg h = h := fun e' => hh e'.symm
    rw [p]
    unfold wv
    rw [ite_eq_left (rfl : h = h), ite_eq_right q, ite_eq_left (rfl : kneg h = kneg h)]
    exact conj_kvec e c
  | isFalse p1 =>
    cases decEq k (kneg h) with
    | isTrue p2 =>
      have p1' : ¬ kneg h = h := fun e' => p1 (p2.trans e')
      rw [p2]
      unfold wv
      rw [ite_eq_right p1', ite_eq_left (rfl : kneg h = kneg h), kneg_kneg, ite_eq_left (rfl : h = h), conj_kvec, conj_conj]
    | isFalse p2 =>
      have q1 : ¬ kneg k = h := fun e' => p2 (by rw [← e', kneg_kneg])
      have q2 : ¬ kneg k = kneg h := fun e' => p1 (by
        have t := congrArg kneg e'
        rw [kneg_kneg, kneg_kneg] at t
        exact t)
      unfold wv
      rw [ite_eq_right p1, ite_eq_right p2, ite_eq_right q1, ite_eq_right q2]
      exact vconj_vz

theorem off_wv (R : Nat) (h e : K3) (c : Cx) (k : K3) (hb : inBox R h = true) (hk : inBox R k = false) :
    wv h e c k = vz := by
  cases decEq k h with
  | isTrue p =>
    rw [p, hb] at hk
    exact Bool.noConfusion hk
  | isFalse p1 =>
    cases decEq k (kneg h) with
    | isTrue p2 =>
      rw [p2, nbox, hb] at hk
      exact Bool.noConfusion hk
    | isFalse p2 =>
      unfold wv
      rw [ite_eq_right p1, ite_eq_right p2]

/-- The coefficient 1. -/
def c1 : Cx := ⟨ratR.one, ratR.zero⟩
/-- The coefficient i. -/
def ci : Cx := ⟨ratR.zero, ratR.one⟩

/-- **The basis on a list of modes**: four fields per mode. -/
def bE : List K3 → Nat → K3 → V
  | [], _ => fun _ => vz
  | h :: _, 0 => wv h (HalfBasis.e1 h) c1
  | h :: _, 1 => wv h (HalfBasis.e1 h) ci
  | h :: _, 2 => wv h (crossI h (HalfBasis.e1 h)) c1
  | h :: _, 3 => wv h (crossI h (HalfBasis.e1 h)) ci
  | _ :: t, n + 4 => bE t n

theorem bE_div : ∀ (H : List K3) (i : Nat) (k : K3), kdot k (bE H i k) = cz
  | [], _, k => kdot_vz k
  | h :: _, 0, k => div_wv h (HalfBasis.e1 h) c1 k (dot_cross h (HalfBasis.auxA h))
  | h :: _, 1, k => div_wv h (HalfBasis.e1 h) ci k (dot_cross h (HalfBasis.auxA h))
  | h :: _, 2, k => div_wv h (crossI h (HalfBasis.e1 h)) c1 k (dot_cross h (HalfBasis.e1 h))
  | h :: _, 3, k => div_wv h (crossI h (HalfBasis.e1 h)) ci k (dot_cross h (HalfBasis.e1 h))
  | _ :: t, n + 4, k => bE_div t n k

theorem bE_conj : ∀ (H : List K3), (∀ h, h ∈ H → h = kneg h → False) →
    ∀ (i : Nat) (k : K3), vconj (bE H i k) = bE H i (kneg k)
  | [], _, _, _ => vconj_vz
  | h :: _, hH, 0, k => conj_wv h (HalfBasis.e1 h) c1 k (hH h (List.Mem.head _))
  | h :: _, hH, 1, k => conj_wv h (HalfBasis.e1 h) ci k (hH h (List.Mem.head _))
  | h :: _, hH, 2, k => conj_wv h (crossI h (HalfBasis.e1 h)) c1 k (hH h (List.Mem.head _))
  | h :: _, hH, 3, k => conj_wv h (crossI h (HalfBasis.e1 h)) ci k (hH h (List.Mem.head _))
  | _ :: t, hH, n + 4, k => bE_conj t (fun h' hm => hH h' (List.Mem.tail _ hm)) n k

theorem bE_off (R : Nat) : ∀ (H : List K3), (∀ h, h ∈ H → inBox R h = true) →
    ∀ (i : Nat) (k : K3), inBox R k = false → bE H i k = vz
  | [], _, _, _, _ => rfl
  | h :: _, hH, 0, k, hk => off_wv R h (HalfBasis.e1 h) c1 k (hH h (List.Mem.head _)) hk
  | h :: _, hH, 1, k, hk => off_wv R h (HalfBasis.e1 h) ci k (hH h (List.Mem.head _)) hk
  | h :: _, hH, 2, k, hk => off_wv R h (crossI h (HalfBasis.e1 h)) c1 k (hH h (List.Mem.head _)) hk
  | h :: _, hH, 3, k, hk => off_wv R h (crossI h (HalfBasis.e1 h)) ci k (hH h (List.Mem.head _)) hk
  | _ :: t, hH, n + 4, k, hk => bE_off R t (fun h' hm => hH h' (List.Mem.tail _ hm)) n k hk

/-- **s(c) vanishes where every basis field does.** -/
theorem sfield_off (E : Nat → K3 → V) (c : Nat → Q) (k : K3) :
    ∀ n : Nat, (∀ i, i < n → E i k = vz) → sfield E c n k = vz
  | 0, _ => rfl
  | n + 1, hE => by
    have e : ∀ q : Q, A ratR.zero (M q ratR.zero) = ratR.zero := fun q => by lib_ring
    show vadd (sfield E c n k) (vsc (c n) (E n k)) = vz
    rw [sfield_off E c k n (fun i hi => hE i (Nat.le.step hi)), hE n (Nat.le_refl _)]
    show (⟨⟨A ratR.zero (M (c n) ratR.zero), A ratR.zero (M (c n) ratR.zero)⟩,
        ⟨A ratR.zero (M (c n) ratR.zero), A ratR.zero (M (c n) ratR.zero)⟩,
        ⟨A ratR.zero (M (c n) ratR.zero), A ratR.zero (M (c n) ratR.zero)⟩⟩ : V)
      = ⟨⟨ratR.zero, ratR.zero⟩, ⟨ratR.zero, ratR.zero⟩, ⟨ratR.zero, ratR.zero⟩⟩
    rw [e]

/-- **hdiv of cn_step for the basis bE H.** -/
theorem hdiv_bE (H : List K3) (n : Nat) : ∀ c k, kdot k (sfield (bE H) c n k) = cz :=
  fun c k => SfieldLin.sfield_div (bE H) c n (fun i k' _ => bE_div H i k') k

/-- **hR of cn_step for the basis bE H** (no mode of H is its own negative). -/
theorem hR_bE (H : List K3) (hH : ∀ h, h ∈ H → h = kneg h → False) (n : Nat) :
    ∀ c k, vconj (sfield (bE H) c n k) = sfield (bE H) c n (kneg k) :=
  fun c k => SfieldLin.sfield_conj (bE H) c n (fun i k' _ => bE_conj H hH i k') k

/-- **hs of cn_step for the basis bE H** (H inside the box). -/
theorem hs_bE (R : Nat) (H : List K3) (hH : ∀ h, h ∈ H → inBox R h = true) (n : Nat) :
    ∀ c k, inBox R k = false → sfield (bE H) c n k = vz :=
  fun c k hk => sfield_off (bE H) c k n (fun i _ => bE_off R H hH i k hk)

end HalfE

#print axioms HalfE.kneg_kneg
#print axioms HalfE.conj_conj
#print axioms HalfE.kdot_vz
#print axioms HalfE.vconj_vz
#print axioms HalfE.wv
#print axioms HalfE.div_wv
#print axioms HalfE.conj_wv
#print axioms HalfE.off_wv
#print axioms HalfE.bE
#print axioms HalfE.bE_div
#print axioms HalfE.bE_conj
#print axioms HalfE.bE_off
#print axioms HalfE.sfield_off
#print axioms HalfE.hdiv_bE
#print axioms HalfE.hR_bE
#print axioms HalfE.hs_bE
