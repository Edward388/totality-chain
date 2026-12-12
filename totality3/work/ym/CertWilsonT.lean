/-
  ym/CertWilsonT — T45, G2c-1: interval certificates that hold for every truncation Kk' ≥ Kk + 1 at once.
  The start check pads the upper end-point values by a tail ε with ε·Tn = 1:
    p_n(t) = cS(t, n, Kk') ∈ [cS(t₁, n, Kk+1), cS(t₂, n, Kk+1) + ε]
  whenever cS(t, n, Kk+1) ≤ cS(t, n, Kk') ≤ cS(t, n, Kk+1) + ε (TruncTail / TruncNum). The rest of the certificate
  (CertSound.checkChainT) is unchanged. Lean 4 core only, no axioms.
-/
import ym.CertWilson

namespace CertWilsonT

open YMChain LinkIntegral SU2Haar SU2Char SU2CharExp CertSound CertWilson

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- start check for t ∈ [a1/b1, a2/b2], upper values padded by 1/Tn -/
def checkStartIT (a1 b1 a2 b2 Kk D Tn : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | m, l :: ls, u :: us =>
    let Pn1 := Wn a1 b1 m (Kk + 1); let Pd1 := Dn b1 m (Kk + 1)
    let Pn2 := Wn a2 b2 m (Kk + 1) * Tn + Dn b2 m (Kk + 1); let Pd2 := Dn b2 m (Kk + 1) * Tn
    let Qn1 := Wn a1 b1 0 (Kk + 1); let Qd1 := Dn b1 0 (Kk + 1)
    let Qn2 := Wn a2 b2 0 (Kk + 1) * Tn + Dn b2 0 (Kk + 1); let Qd2 := Dn b2 0 (Kk + 1) * Tn
    (Nat.ble (Pn2 * Pd1 * Qd1 * Qd2 * D) (u * (Qn1 * Qd2 * Pd1 * Pd2)) &&
      Nat.ble (l * (Qn2 * Qd1 * Pd1 * Pd2)) (Pn1 * Pd2 * Qd1 * Qd2 * D)) &&
      checkStartIT a1 b1 a2 b2 Kk D Tn (m + 1) ls us

theorem pad_exact (t2 ε : R) (a2 b2 n Kk Tn : Nat) (hε : K.mul ε (cN K Tn) = K.one)
    (e : K.mul (cS K O F t2 n (Kk + 1)) (cN K (Dn b2 n (Kk + 1))) = cN K (Wn a2 b2 n (Kk + 1))) :
    K.mul (K.add (cS K O F t2 n (Kk + 1)) ε) (cN K (Dn b2 n (Kk + 1) * Tn))
      = cN K (Wn a2 b2 n (Kk + 1) * Tn + Dn b2 n (Kk + 1)) := by
  rw [cN_add, cN_mul, cN_mul, ← e]
  have : K.mul (K.add (cS K O F t2 n (Kk + 1)) ε) (K.mul (cN K (Dn b2 n (Kk + 1))) (cN K Tn))
      = K.add (K.mul (K.mul (cS K O F t2 n (Kk + 1)) (cN K (Dn b2 n (Kk + 1)))) (cN K Tn))
          (K.mul (K.mul ε (cN K Tn)) (cN K (Dn b2 n (Kk + 1)))) := by lib_ring
  rw [this, hε, K.one_mul]

/-- **Bracket for every truncation Kk' between Kk + 1 and the tail bound.** -/
theorem start_bracketIT (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t t1 t2 ε : R) (ht10 : O.le K.zero t1)
    (h1t : O.le t1 t) (ht2 : O.le t t2) (a1 b1 a2 b2 Kk D Tn Kk' : Nat) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hTn : 1 ≤ Tn)
    (e1 : K.mul t1 (cN K b1) = cN K a1) (e2 : K.mul t2 (cN K b2) = cN K a2) (hQn : 1 ≤ Wn a1 b1 0 (Kk + 1))
    (hε : K.mul ε (cN K Tn) = K.one)
    (hlo : ∀ n, O.le (cS K O F t n (Kk + 1)) (cS K O F t n Kk'))
    (hup : ∀ n, O.le (cS K O F t n Kk') (K.add (cS K O F t n (Kk + 1)) ε)) :
    ∀ (m : Nat) (l u : List Nat), checkStartIT a1 b1 a2 b2 Kk D Tn m l u = true →
      Brk K O (cN K D) (MigdalCone.lmap (fun n => K.mul (cS K O F t n Kk') (F.inv (cS K O F t 0 Kk'))) m l.length) l u
  | _, [], [], _ => trivial
  | _, [], _ :: _, h => Bool.noConfusion h
  | _, _ :: _, [], h => Bool.noConfusion h
  | m, l :: ls, u :: us, h => by
    have hc := and_true_l h
    have cu := Nat.le_of_ble_eq_true (and_true_l hc)
    have cl := Nat.le_of_ble_eq_true (and_true_r hc)
    have ht0 : O.le K.zero t := O.le_trans _ _ _ ht10 h1t
    let Pd1 := Dn b1 m (Kk + 1); let Pd2 := Dn b2 m (Kk + 1) * Tn
    let Qd1 := Dn b1 0 (Kk + 1); let Qd2 := Dn b2 0 (Kk + 1) * Tn
    let Pn2 := Wn a2 b2 m (Kk + 1) * Tn + Dn b2 m (Kk + 1)
    let Qn2 := Wn a2 b2 0 (Kk + 1) * Tn + Dn b2 0 (Kk + 1)
    have lo : ∀ n, O.le (cS K O F t1 n (Kk + 1)) (cS K O F t n Kk') := fun n =>
      O.le_trans _ _ _ (cS_mono K O F h1 h10 t1 t ht10 h1t n _) (hlo n)
    have hi : ∀ n, O.le (cS K O F t n Kk') (K.add (cS K O F t2 n (Kk + 1)) ε) := fun n =>
      O.le_trans _ _ _ (hup n) (O.add_le_add _ _ _ _ (cS_mono K O F h1 h10 t t2 ht0 ht2 n _) (O.le_refl ε))
    have sp := sandwich_scale K O h1 (cS K O F t m Kk') (cS K O F t1 m (Kk + 1)) (K.add (cS K O F t2 m (Kk + 1)) ε)
      Pd1 (Wn a1 b1 m (Kk + 1)) Pd2 Pn2 (Qd1 * Qd2)
      (lo m) (hi m) (cS_exact K O F h1 h10 t1 a1 b1 m e1 _)
      (pad_exact K O F t2 ε a2 b2 m Kk Tn hε (cS_exact K O F h1 h10 t2 a2 b2 m e2 _))
    have sq := sandwich_scale K O h1 (cS K O F t 0 Kk') (cS K O F t1 0 (Kk + 1)) (K.add (cS K O F t2 0 (Kk + 1)) ε)
      Qd1 (Wn a1 b1 0 (Kk + 1)) Qd2 Qn2 (Pd1 * Pd2)
      (lo 0) (hi 0) (cS_exact K O F h1 h10 t1 a1 b1 0 e1 _)
      (pad_exact K O F t2 ε a2 b2 0 Kk Tn hε (cS_exact K O F h1 h10 t2 a2 b2 0 e2 _))
    have eE : Qd1 * Qd2 * (Pd1 * Pd2) = Pd1 * Pd2 * (Qd1 * Qd2) := by lib_nat
    rw [eE] at sq
    let E2 := cN K (Pd1 * Pd2 * (Qd1 * Qd2))
    have Dpos : ∀ b n, 1 ≤ b → 1 ≤ Dn b n (Kk + 1) := fun b n hb => Nat.mul_le_mul (pow_ge b _ hb) (fact_ge _)
    have DposT : ∀ b n, 1 ≤ b → 1 ≤ Dn b n (Kk + 1) * Tn := fun b n hb => Nat.mul_le_mul (Dpos b n hb) hTn
    have Ep : 1 ≤ Pd1 * Pd2 * (Qd1 * Qd2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Dpos b1 m hb1) (DposT b2 m hb2)) (Nat.mul_le_mul (Dpos b1 0 hb1) (DposT b2 0 hb2))
    have Epos := pos_of_ge_one K O h1 h10 _ Ep
    have q0 : O.le K.zero (cS K O F t 0 Kk') :=
      O.le_trans _ _ _ (cS_nn K O F h1 h10 t ht0 0 _) (hlo 0)
    have qn : cS K O F t 0 Kk' ≠ K.zero := by
      intro e
      have lo' := sq.1
      rw [e, K.mul_comm, DetChain.mul_zero] at lo'
      have g := cN_mono K O h1 1 (Wn a1 b1 0 (Kk + 1) * Qd2 * (Pd1 * Pd2))
        (Nat.mul_le_mul (Nat.mul_le_mul hQn (DposT b2 0 hb2)) (Nat.mul_le_mul (Dpos b1 m hb1) (DposT b2 m hb2)))
      rw [cN_one] at g
      exact h10 (O.le_antisymm _ _ (O.le_trans _ _ _ g lo') h1)
    have qb := CertSound.quot_bracket K O F h1 (cS K O F t m Kk') (cS K O F t 0 Kk') E2
      (Wn a1 b1 m (Kk + 1) * Pd2 * (Qd1 * Qd2)) (Pn2 * Pd1 * (Qd1 * Qd2))
      (Wn a1 b1 0 (Kk + 1) * Qd2 * (Pd1 * Pd2)) (Qn2 * Qd1 * (Pd1 * Pd2)) D l u
      (O.le_trans _ _ _ (cS_nn K O F h1 h10 t ht0 m _) (hlo m)) q0 qn Epos.1 Epos.2 sp.1 sp.2 sq.1 sq.2
      (by
        have e : Pn2 * Pd1 * (Qd1 * Qd2) * D = Pn2 * Pd1 * Qd1 * Qd2 * D := by lib_nat
        have e' : u * (Wn a1 b1 0 (Kk + 1) * Qd2 * (Pd1 * Pd2)) = u * (Wn a1 b1 0 (Kk + 1) * Qd2 * Pd1 * Pd2) := by lib_nat
        rw [e, e']; exact cu)
      (by
        have e : l * (Qn2 * Qd1 * (Pd1 * Pd2)) = l * (Qn2 * Qd1 * Pd1 * Pd2) := by lib_nat
        have e' : Wn a1 b1 m (Kk + 1) * Pd2 * (Qd1 * Qd2) * D = Wn a1 b1 m (Kk + 1) * Pd2 * Qd1 * Qd2 * D := by lib_nat
        rw [e, e']; exact cl)
    exact ⟨⟨qb.1, qb.2.1, qb.2.2⟩, start_bracketIT h1 h10 t t1 t2 ε ht10 h1t ht2 a1 b1 a2 b2 Kk D Tn Kk' hb1 hb2 hTn
      e1 e2 hQn hε hlo hup (m + 1) ls us (and_true_r h)⟩

/-- **Certified for every t in an interval and every truncation Kk' within the tail bound.** -/
theorem certified_intervalT (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (t t1 t2 ε : R) (ht10 : O.le K.zero t1) (h1t : O.le t1 t) (ht2 : O.le t t2)
    (a1 b1 a2 b2 Kk D Tn ML : Nat) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hD : 1 ≤ D) (hTn : 1 ≤ Tn)
    (e1 : K.mul t1 (cN K b1) = cN K a1) (e2 : K.mul t2 (cN K b2) = cN K a2) (hε : K.mul ε (cN K Tn) = K.one)
    (la ua : List Nat) (ss : List StepT)
    (hQn : Nat.ble 1 (Wn a1 b1 0 (Kk + 1)) = true) (hS : checkStartIT a1 b1 a2 b2 Kk D Tn 1 la ua = true)
    (hC : checkChainT D ML la ua ss = true) (Kk2 : Nat)
    (hlo : ∀ n, O.le (cS K O F t n (Kk + 1)) (cS K O F t n (Kk2 + 1)))
    (hup : ∀ n, O.le (cS K O F t n (Kk2 + 1)) (K.add (cS K O F t n (Kk + 1)) ε)) :
    ∀ j, ConeBound.Bd K O (pwR K h 4) 0
      (K.one :: MigdalCone.mkIt K O F ML (WilsonCone.wl K O F t Kk2 (la.length + 1)).tail (ss.length + j)) := by
  have sb := start_bracketIT K O F h1 h10 t t1 t2 ε ht10 h1t ht2 a1 b1 a2 b2 Kk D Tn (Kk2 + 1) hb1 hb2 hTn e1 e2
    (Nat.le_of_ble_eq_true hQn) hε hlo hup 1 la ua hS
  have hd : (WilsonCone.wl K O F t Kk2 (la.length + 1)).tail
      = MigdalCone.lmap (fun n => K.mul (cS K O F t n (Kk2 + 1)) (F.inv (cS K O F t 0 (Kk2 + 1)))) 1 la.length := rfl
  have cs := chain_soundT K O F h1 h10 h hh h0 D ML hD ss _ la ua sb hC
  intro j
  rw [mkIt_add, hd]
  exact MigdalCone.mk_forever16 K O F h1 h10 h hh h0 _ cs ML j

end CertWilsonT

#print axioms CertWilsonT.start_bracketIT
#print axioms CertWilsonT.certified_intervalT
