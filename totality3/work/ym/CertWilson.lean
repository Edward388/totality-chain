/-
  ym/CertWilson — T45, middle range, Lean side step 6: exact Wilson start values for the certificate.

  For t = a/b (t · cN(b) = cN(a)), the truncated character coefficients of the Wilson weight are exact rationals:
    Wn / Dn      W n 0 = 0,  W n (K+1) = (W n K + P(n+2K,0,n)·a^{n+2K}) · b²(n+2K+1)(n+2K+2),
                 Dn n K = b^{n+2K} · (n+2K)!
    cS_exact     cS t n K · cN(Dn n K) = cN(W n K)
    exact_quot   p·cN(Pd) = cN(Pn), q·cN(Qd) = cN(Qn), Qn, Pd, Qd ≥ 1 and natural checks
                 Pn·Qd·D ≤ u·(Qn·Pd), l·(Qn·Pd) ≤ Pn·Qd·D  ⇒  cN(l) ≤ (p/q)·cN(D) ≤ cN(u)
    checkStart / start_bracket   the Wilson list WilsonCone.wl is bracketed by the supplied (la, ua)
    certified_forever            start bracket + passing chain certificate ⇒ the 4D Migdal flow from the Wilson weight
                                 enters Cone(1/16) after the certified steps and stays there forever.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.CertSound

namespace CertWilson

open YMChain LinkIntegral SU2Haar SU2Char SU2CharExp CertSound

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

def Wn (a b n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (Wn a b n k + P (n + 2 * k) 0 n * a ^ (n + 2 * k)) * (b * b * (n + 2 * k + 1) * (n + 2 * k + 2))

def Dn (b n k : Nat) : Nat := b ^ (n + 2 * k) * fact (n + 2 * k)

theorem fact_succ2 (m : Nat) : fact (m + 2) = fact m * (m + 1) * (m + 2) := rfl

/-- **Exact values.** -/
theorem cS_exact (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (a b n : Nat)
    (ht : K.mul t (cN K b) = cN K a) : ∀ k, K.mul (cS K O F t n k) (cN K (Dn b n k)) = cN K (Wn a b n k)
  | 0 => by show K.mul K.zero _ = cN K 0; rw [K.mul_comm, DetChain.mul_zero]; rfl
  | k + 1 => by
    have ih := cS_exact h1 h10 t a b n ht k
    let m := n + 2 * k
    have fp := pos_of_ge_one K O h1 h10 (fact m) (fact_pos m)
    have fi := F.mul_inv _ fp.2
    have eD : Dn b n (k + 1) = Dn b n k * (b * b * (m + 1) * (m + 2)) := by
      show b ^ (n + 2 * (k + 1)) * fact (n + 2 * (k + 1)) = b ^ m * fact m * (b * b * (m + 1) * (m + 2))
      rw [show n + 2 * (k + 1) = n + 2 * k + 2 by lib_nat, fact_succ2]
      show b ^ m * b * b * (fact m * (m + 1) * (m + 2)) = _
      lib_nat
    have eW : Wn a b n (k + 1) = (Wn a b n k + P m 0 n * a ^ m) * (b * b * (m + 1) * (m + 2)) := rfl
    have tm : K.mul (term K O F t n k) (cN K (Dn b n k)) = cN K (P m 0 n * a ^ m) := by
      show K.mul (K.mul (K.mul (pwR K t m) (F.inv (cN K (fact m)))) (cN K (P m 0 n))) (cN K (b ^ m * fact m)) = _
      rw [cN_mul, cN_mul, CertSound.cN_pow, CertSound.cN_pow, ← ht, GKS2.pwR_mul]
      have : K.mul (K.mul (K.mul (pwR K t m) (F.inv (cN K (fact m)))) (cN K (P m 0 n))) (K.mul (pwR K (cN K b) m) (cN K (fact m)))
          = K.mul (K.mul (cN K (P m 0 n)) (K.mul (pwR K t m) (pwR K (cN K b) m))) (K.mul (cN K (fact m)) (F.inv (cN K (fact m)))) := by lib_ring
      rw [this, fi, K.mul_comm _ K.one, K.one_mul]
    show K.mul (K.add (cS K O F t n k) (term K O F t n k)) (cN K (Dn b n (k + 1))) = cN K (Wn a b n (k + 1))
    rw [eD, eW, cN_mul K (Dn b n k) (b * b * (m + 1) * (m + 2)), cN_mul K (Wn a b n k + P m 0 n * a ^ m) (b * b * (m + 1) * (m + 2)), cN_add]
    have : K.mul (K.add (cS K O F t n k) (term K O F t n k)) (K.mul (cN K (Dn b n k)) (cN K (b * b * (m + 1) * (m + 2))))
        = K.mul (K.add (K.mul (cS K O F t n k) (cN K (Dn b n k))) (K.mul (term K O F t n k) (cN K (Dn b n k))))
            (cN K (b * b * (m + 1) * (m + 2))) := by lib_ring
    rw [this, ih, tm]

/-- **Bracket of an exact quotient.** -/
theorem exact_quot (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (p q : R) (Pn Pd Qn Qd D l u : Nat)
    (hp0 : O.le K.zero p) (hq0 : O.le K.zero q) (hPd : 1 ≤ Pd) (hQd : 1 ≤ Qd) (hQn : 1 ≤ Qn)
    (ep : K.mul p (cN K Pd) = cN K Pn) (eq : K.mul q (cN K Qd) = cN K Qn)
    (cu : Pn * Qd * D ≤ u * (Qn * Pd)) (cl : l * (Qn * Pd) ≤ Pn * Qd * D) :
    O.le K.zero (K.mul p (F.inv q)) ∧
    O.le (cN K l) (K.mul (K.mul p (F.inv q)) (cN K D)) ∧ O.le (K.mul (K.mul p (F.inv q)) (cN K D)) (cN K u) := by
  have Pp := pos_of_ge_one K O h1 h10 Pd hPd
  have Qp := pos_of_ge_one K O h1 h10 Qd hQd
  let E2 := K.mul (cN K Pd) (cN K Qd)
  have E20 : O.le K.zero E2 := O.mul_nonneg _ _ Pp.1 Qp.1
  have E2n : E2 ≠ K.zero := fun e => Qp.2 (O.pos_mul_eq_zero _ _ Pp.1 Pp.2 e)
  have pE : K.mul p E2 = cN K (Pn * Qd) := by
    show K.mul p (K.mul (cN K Pd) (cN K Qd)) = _
    rw [cN_mul, ← ep]; lib_ring
  have qE : K.mul q E2 = cN K (Qn * Pd) := by
    show K.mul q (K.mul (cN K Pd) (cN K Qd)) = _
    rw [cN_mul, ← eq]; lib_ring
  have qn : q ≠ K.zero := by
    intro e
    rw [e, K.mul_comm, DetChain.mul_zero] at eq
    have g := cN_mono K O h1 1 Qn hQn
    rw [cN_one, ← eq] at g
    exact h10 (O.le_antisymm _ _ g h1)
  exact CertSound.quot_bracket K O F h1 p q E2 (Pn * Qd) (Pn * Qd) (Qn * Pd) (Qn * Pd) D l u hp0 hq0 qn E20 E2n
    (by rw [pE]; exact O.le_refl _) (by rw [pE]; exact O.le_refl _) (by rw [qE]; exact O.le_refl _)
    (by rw [qE]; exact O.le_refl _) cu cl

theorem fact_ge (n : Nat) : 1 ≤ fact n := fact_pos n

theorem pow_ge (b k : Nat) (hb : 1 ≤ b) : 1 ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => exact Nat.mul_le_mul ih hb

/-- the start check -/
def checkStart (a b Kk D : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | m, l :: ls, u :: us =>
    (Nat.ble (Wn a b m (Kk + 1) * Dn b 0 (Kk + 1) * D) (u * (Wn a b 0 (Kk + 1) * Dn b m (Kk + 1))) &&
      Nat.ble (l * (Wn a b 0 (Kk + 1) * Dn b m (Kk + 1))) (Wn a b m (Kk + 1) * Dn b 0 (Kk + 1) * D)) &&
      checkStart a b Kk D (m + 1) ls us

/-- **The Wilson start is bracketed.** -/
theorem start_bracket (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (a b Kk D : Nat)
    (hb : 1 ≤ b) (ht : K.mul t (cN K b) = cN K a) (hQn : 1 ≤ Wn a b 0 (Kk + 1)) :
    ∀ (m : Nat) (l u : List Nat), checkStart a b Kk D m l u = true →
      Brk K O (cN K D) (MigdalCone.lmap (fun n => K.mul (cS K O F t n (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))) m l.length) l u
  | _, [], [], _ => trivial
  | _, [], _ :: _, h => Bool.noConfusion h
  | _, _ :: _, [], h => Bool.noConfusion h
  | m, l :: ls, u :: us, h => by
    have hc := and_true_l h
    have cu := Nat.le_of_ble_eq_true (and_true_l hc)
    have cl := Nat.le_of_ble_eq_true (and_true_r hc)
    have eq := exact_quot K O F h1 h10 (cS K O F t m (Kk + 1)) (cS K O F t 0 (Kk + 1))
      (Wn a b m (Kk + 1)) (Dn b m (Kk + 1)) (Wn a b 0 (Kk + 1)) (Dn b 0 (Kk + 1)) D l u
      (cS_nn K O F h1 h10 t ht0 m (Kk + 1)) (cS_nn K O F h1 h10 t ht0 0 (Kk + 1))
      (Nat.mul_le_mul (pow_ge b _ hb) (fact_ge _)) (Nat.mul_le_mul (pow_ge b _ hb) (fact_ge _)) hQn
      (cS_exact K O F h1 h10 t a b m ht (Kk + 1)) (cS_exact K O F h1 h10 t a b 0 ht (Kk + 1)) cu cl
    exact ⟨⟨eq.1, eq.2.1, eq.2.2⟩, start_bracket h1 h10 t ht0 a b Kk D hb ht hQn (m + 1) ls us (and_true_r h)⟩

theorem mkIt_add (L : Nat) (x : List R) (s : Nat) : ∀ j, MigdalCone.mkIt K O F L x (s + j)
    = MigdalCone.mkIt K O F L (MigdalCone.mkIt K O F L x s) j
  | 0 => rfl
  | j + 1 => by
    show (MigdalCone.mk K O F L (MigdalCone.mkIt K O F L x (s + j))).tail = (MigdalCone.mk K O F L (MigdalCone.mkIt K O F L _ j)).tail
    rw [mkIt_add L x s j]

/-- **Certified: the 4D Migdal flow from the Wilson weight at t = a/b enters Cone(1/16) after the certified number of
  steps and stays there forever.** -/
theorem certified_forever (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (t : R) (ht0 : O.le K.zero t) (a b Kk D ML : Nat) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (ht : K.mul t (cN K b) = cN K a) (l0 : Nat) (la ua : List Nat) (ss : List StepData)
    (hQn : Nat.ble 1 (Wn a b 0 (Kk + 1)) = true) (hS : checkStart a b Kk D 0 (l0 :: la) ua = true)
    (hC : checkChain D ML (l0 :: la) ua ss = true) :
    ∀ j, ConeBound.Bd K O (pwR K h 4) 0
      (K.one :: MigdalCone.mkIt K O F ML (WilsonCone.wl K O F t Kk (la.length + 1)).tail (ss.length + j)) := by
  have sb := start_bracket K O F h1 h10 t ht0 a b Kk D hb ht (Nat.le_of_ble_eq_true hQn) 0 (l0 :: la) ua hS
  have c0 := c0_ge_one K O F h1 h10 t ht0 Kk
  have hd : WilsonCone.wl K O F t Kk (la.length + 1) = K.one :: (WilsonCone.wl K O F t Kk (la.length + 1)).tail := by
    show K.mul _ (F.inv _) :: _ = K.one :: _
    rw [F.mul_inv _ (MigdalStrong.ne_of_one_le K O h1 h10 _ c0)]
    rfl
  have sb' : Brk K O (cN K D) (WilsonCone.wl K O F t Kk (la.length + 1)) (l0 :: la) ua := sb
  rw [hd] at sb'
  have cs := chain_sound K O F h1 h10 h hh h0 D ML hD ss _ (l0 :: la) ua sb' hC
  intro j
  rw [mkIt_add]
  exact MigdalCone.mk_forever16 K O F h1 h10 h hh h0 _ cs ML j

/-- **Certified (exact head version).** -/
theorem certified_foreverT (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (t : R) (ht0 : O.le K.zero t) (a b Kk D ML : Nat) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (ht : K.mul t (cN K b) = cN K a) (la ua : List Nat) (ss : List StepT)
    (hQn : Nat.ble 1 (Wn a b 0 (Kk + 1)) = true) (hS : checkStart a b Kk D 1 la ua = true)
    (hC : checkChainT D ML la ua ss = true) :
    ∀ j, ConeBound.Bd K O (pwR K h 4) 0
      (K.one :: MigdalCone.mkIt K O F ML (WilsonCone.wl K O F t Kk (la.length + 1)).tail (ss.length + j)) := by
  have sb := start_bracket K O F h1 h10 t ht0 a b Kk D hb ht (Nat.le_of_ble_eq_true hQn) 1 la ua hS
  have c0 := c0_ge_one K O F h1 h10 t ht0 Kk
  have hd : (WilsonCone.wl K O F t Kk (la.length + 1)).tail
      = MigdalCone.lmap (fun n => K.mul (cS K O F t n (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))) 1 la.length := rfl
  have cs := chain_soundT K O F h1 h10 h hh h0 D ML hD ss _ la ua sb hC
  intro j
  rw [mkIt_add, hd]

  exact MigdalCone.mk_forever16 K O F h1 h10 h hh h0 _ cs ML j

/-! ### intervals of couplings -/

/-- the truncated character coefficients increase with t -/
theorem cS_mono (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t t' : R) (ht0 : O.le K.zero t) (htt : O.le t t')
    (n : Nat) : ∀ k, O.le (cS K O F t n k) (cS K O F t' n k)
  | 0 => O.le_refl _
  | k + 1 => by
    refine O.add_le_add _ _ _ _ (cS_mono h1 h10 t t' ht0 htt n k) ?_
    show O.le (K.mul (K.mul (pwR K t (n + 2 * k)) _) _) (K.mul (K.mul (pwR K t' (n + 2 * k)) _) _)
    have fp := pos_of_ge_one K O h1 h10 (fact (n + 2 * k)) (fact_pos _)
    have c := O.mul_nonneg _ _ (F.inv_pos _ fp.1 fp.2) (cN_nn K O h1 (P (n + 2 * k) 0 n))
    have p := SU2Strong4D.pw_mono K O h1 t t' ht0 htt (n + 2 * k)
    have := O.mul_le_mul_right _ _ _ p c
    have e1 : ∀ s : R, K.mul (K.mul (pwR K s (n + 2 * k)) (F.inv (cN K (fact (n + 2 * k))))) (cN K (P (n + 2 * k) 0 n))
        = K.mul (pwR K s (n + 2 * k)) (K.mul (F.inv (cN K (fact (n + 2 * k)))) (cN K (P (n + 2 * k) 0 n))) := fun s => by lib_ring
    rw [e1, e1]; exact this

/-- start check for an interval t ∈ [a1/b1, a2/b2] -/
def checkStartI (a1 b1 a2 b2 Kk D : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | m, l :: ls, u :: us =>
    let Pn1 := Wn a1 b1 m (Kk + 1); let Pd1 := Dn b1 m (Kk + 1)
    let Pn2 := Wn a2 b2 m (Kk + 1); let Pd2 := Dn b2 m (Kk + 1)
    let Qn1 := Wn a1 b1 0 (Kk + 1); let Qd1 := Dn b1 0 (Kk + 1)
    let Qn2 := Wn a2 b2 0 (Kk + 1); let Qd2 := Dn b2 0 (Kk + 1)
    -- p ∈ [Pn1/Pd1, Pn2/Pd2], q ∈ [Qn1/Qd1, Qn2/Qd2], scale E = Pd1 Pd2 Qd1 Qd2
    (Nat.ble (Pn2 * Pd1 * Qd1 * Qd2 * D) (u * (Qn1 * Qd2 * Pd1 * Pd2)) &&
      Nat.ble (l * (Qn2 * Qd1 * Pd1 * Pd2)) (Pn1 * Pd2 * Qd1 * Qd2 * D)) &&
      checkStartI a1 b1 a2 b2 Kk D (m + 1) ls us

theorem sandwich_scale (h1 : O.le K.zero K.one) (p plo phi : R) (A1 B1 A2 B2 X : Nat)
    (hlo : O.le plo p) (hhi : O.le p phi) (e1 : K.mul plo (cN K A1) = cN K B1) (e2 : K.mul phi (cN K A2) = cN K B2) :
    O.le (cN K (B1 * A2 * X)) (K.mul p (cN K (A1 * A2 * X))) ∧ O.le (K.mul p (cN K (A1 * A2 * X))) (cN K (B2 * A1 * X)) := by
  have E0 := cN_nn K O h1 (A1 * A2 * X)
  constructor
  · have m := O.mul_le_mul_right _ _ _ hlo E0
    have e : K.mul plo (cN K (A1 * A2 * X)) = cN K (B1 * A2 * X) := by
      rw [cN_mul, cN_mul, cN_mul, cN_mul, ← e1]; lib_ring
    rw [e] at m; exact m
  · have m := O.mul_le_mul_right _ _ _ hhi E0
    have e : K.mul phi (cN K (A1 * A2 * X)) = cN K (B2 * A1 * X) := by
      rw [cN_mul, cN_mul, cN_mul, cN_mul, ← e2]; lib_ring
    rw [e] at m; exact m

/-- **The Wilson list for every t ∈ [t₁, t₂] is bracketed.** -/
theorem start_bracketI (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t t1 t2 : R) (ht10 : O.le K.zero t1)
    (h1t : O.le t1 t) (ht2 : O.le t t2) (a1 b1 a2 b2 Kk D : Nat) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (e1 : K.mul t1 (cN K b1) = cN K a1) (e2 : K.mul t2 (cN K b2) = cN K a2) (hQn : 1 ≤ Wn a1 b1 0 (Kk + 1)) :
    ∀ (m : Nat) (l u : List Nat), checkStartI a1 b1 a2 b2 Kk D m l u = true →
      Brk K O (cN K D) (MigdalCone.lmap (fun n => K.mul (cS K O F t n (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))) m l.length) l u
  | _, [], [], _ => trivial
  | _, [], _ :: _, h => Bool.noConfusion h
  | _, _ :: _, [], h => Bool.noConfusion h
  | m, l :: ls, u :: us, h => by
    have hc := and_true_l h
    have cu := Nat.le_of_ble_eq_true (and_true_l hc)
    have cl := Nat.le_of_ble_eq_true (and_true_r hc)
    have ht0 : O.le K.zero t := O.le_trans _ _ _ ht10 h1t
    let Pd1 := Dn b1 m (Kk + 1); let Pd2 := Dn b2 m (Kk + 1); let Qd1 := Dn b1 0 (Kk + 1); let Qd2 := Dn b2 0 (Kk + 1)
    have sp := sandwich_scale K O h1 (cS K O F t m (Kk + 1)) (cS K O F t1 m (Kk + 1)) (cS K O F t2 m (Kk + 1))
      Pd1 (Wn a1 b1 m (Kk + 1)) Pd2 (Wn a2 b2 m (Kk + 1)) (Qd1 * Qd2)
      (cS_mono K O F h1 h10 t1 t ht10 h1t m _) (cS_mono K O F h1 h10 t t2 ht0 ht2 m _)
      (cS_exact K O F h1 h10 t1 a1 b1 m e1 _) (cS_exact K O F h1 h10 t2 a2 b2 m e2 _)
    have sq := sandwich_scale K O h1 (cS K O F t 0 (Kk + 1)) (cS K O F t1 0 (Kk + 1)) (cS K O F t2 0 (Kk + 1))
      Qd1 (Wn a1 b1 0 (Kk + 1)) Qd2 (Wn a2 b2 0 (Kk + 1)) (Pd1 * Pd2)
      (cS_mono K O F h1 h10 t1 t ht10 h1t 0 _) (cS_mono K O F h1 h10 t t2 ht0 ht2 0 _)
      (cS_exact K O F h1 h10 t1 a1 b1 0 e1 _) (cS_exact K O F h1 h10 t2 a2 b2 0 e2 _)
    have eE : Qd1 * Qd2 * (Pd1 * Pd2) = Pd1 * Pd2 * (Qd1 * Qd2) := by lib_nat
    rw [eE] at sq
    let E2 := cN K (Pd1 * Pd2 * (Qd1 * Qd2))
    have Dpos : ∀ b n, 1 ≤ b → 1 ≤ Dn b n (Kk + 1) := fun b n hb => Nat.mul_le_mul (pow_ge b _ hb) (fact_ge _)
    have Ep : 1 ≤ Pd1 * Pd2 * (Qd1 * Qd2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Dpos b1 m hb1) (Dpos b2 m hb2)) (Nat.mul_le_mul (Dpos b1 0 hb1) (Dpos b2 0 hb2))
    have Epos := pos_of_ge_one K O h1 h10 _ Ep
    have q0 : O.le K.zero (cS K O F t 0 (Kk + 1)) := cS_nn K O F h1 h10 t ht0 0 _
    have qn : cS K O F t 0 (Kk + 1) ≠ K.zero := by
      intro e
      have lo := sq.1
      rw [e, K.mul_comm, DetChain.mul_zero] at lo
      have g := cN_mono K O h1 1 (Wn a1 b1 0 (Kk + 1) * Qd2 * (Pd1 * Pd2))
        (Nat.mul_le_mul (Nat.mul_le_mul hQn (Dpos b2 0 hb2)) (Nat.mul_le_mul (Dpos b1 m hb1) (Dpos b2 m hb2)))
      rw [cN_one] at g
      exact h10 (O.le_antisymm _ _ (O.le_trans _ _ _ g lo) h1)
    have qb := CertSound.quot_bracket K O F h1 (cS K O F t m (Kk + 1)) (cS K O F t 0 (Kk + 1)) E2
      (Wn a1 b1 m (Kk + 1) * Pd2 * (Qd1 * Qd2)) (Wn a2 b2 m (Kk + 1) * Pd1 * (Qd1 * Qd2))
      (Wn a1 b1 0 (Kk + 1) * Qd2 * (Pd1 * Pd2)) (Wn a2 b2 0 (Kk + 1) * Qd1 * (Pd1 * Pd2)) D l u
      (cS_nn K O F h1 h10 t ht0 m _) q0 qn Epos.1 Epos.2 sp.1 sp.2 sq.1 sq.2
      (by
        have e : Wn a2 b2 m (Kk + 1) * Pd1 * (Qd1 * Qd2) * D = Wn a2 b2 m (Kk + 1) * Pd1 * Qd1 * Qd2 * D := by lib_nat
        have e' : u * (Wn a1 b1 0 (Kk + 1) * Qd2 * (Pd1 * Pd2)) = u * (Wn a1 b1 0 (Kk + 1) * Qd2 * Pd1 * Pd2) := by lib_nat
        rw [e, e']; exact cu)
      (by
        have e : l * (Wn a2 b2 0 (Kk + 1) * Qd1 * (Pd1 * Pd2)) = l * (Wn a2 b2 0 (Kk + 1) * Qd1 * Pd1 * Pd2) := by lib_nat
        have e' : Wn a1 b1 m (Kk + 1) * Pd2 * (Qd1 * Qd2) * D = Wn a1 b1 m (Kk + 1) * Pd2 * Qd1 * Qd2 * D := by lib_nat
        rw [e, e']; exact cl)
    exact ⟨⟨qb.1, qb.2.1, qb.2.2⟩, start_bracketI h1 h10 t t1 t2 ht10 h1t ht2 a1 b1 a2 b2 Kk D hb1 hb2 e1 e2 hQn (m + 1) ls us (and_true_r h)⟩

/-- **Certified for every t in an interval.** -/
theorem certified_interval (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (t t1 t2 : R) (ht10 : O.le K.zero t1) (h1t : O.le t1 t) (ht2 : O.le t t2)
    (a1 b1 a2 b2 Kk D ML : Nat) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hD : 1 ≤ D)
    (e1 : K.mul t1 (cN K b1) = cN K a1) (e2 : K.mul t2 (cN K b2) = cN K a2) (la ua : List Nat) (ss : List StepT)
    (hQn : Nat.ble 1 (Wn a1 b1 0 (Kk + 1)) = true) (hS : checkStartI a1 b1 a2 b2 Kk D 1 la ua = true)
    (hC : checkChainT D ML la ua ss = true) :
    ∀ j, ConeBound.Bd K O (pwR K h 4) 0
      (K.one :: MigdalCone.mkIt K O F ML (WilsonCone.wl K O F t Kk (la.length + 1)).tail (ss.length + j)) := by
  have sb := start_bracketI K O F h1 h10 t t1 t2 ht10 h1t ht2 a1 b1 a2 b2 Kk D hb1 hb2 e1 e2
    (Nat.le_of_ble_eq_true hQn) 1 la ua hS
  have hd : (WilsonCone.wl K O F t Kk (la.length + 1)).tail
      = MigdalCone.lmap (fun n => K.mul (cS K O F t n (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))) 1 la.length := rfl
  have cs := chain_soundT K O F h1 h10 h hh h0 D ML hD ss _ la ua sb hC
  intro j
  rw [mkIt_add, hd]
  exact MigdalCone.mk_forever16 K O F h1 h10 h hh h0 _ cs ML j

end CertWilson

#print axioms CertWilson.cS_exact
#print axioms CertWilson.start_bracket
#print axioms CertWilson.certified_forever
#print axioms CertWilson.certified_foreverT
#print axioms CertWilson.certified_interval
