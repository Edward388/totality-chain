/-
  ym/TMCertT — T45, G2c-2: Taylor-model certificates valid for every truncation Kk' ≥ Kk + 1 at once: the start
  values get their remainder radius enlarged by p = S·ε, where ε bounds the truncation tail
  (cS(Kk+1) ≤ cS(Kk') ≤ cS(Kk+1) + ε, TruncCert). Lean 4 core only, no axioms.
-/
import ym.TMCert

namespace TMCertT

open YMChain SU2Char Signed TMZ TMOpsZ TMChain MigdalCone LinkIntegral Projective ProjMK TMCert

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

def padT (x : TM) (p : Nat) : TM := (x.1, x.2 + p)

def startTP (S D Kk L : Nat) (x : TM) (p : Nat) : Bool × List TM :=
  lmapB (fun n => ((cST S D x n (Kk + 1)).1, padT (cST S D x n (Kk + 1)).2 p)) 0 L

def modelCP (S D L Kk T0 H p : Nat) (gs : List TM) : Bool :=
  (startTP S D Kk (L + 1) (tT T0 H) p).1 && (posT (padT (cST S D (tT T0 H) 0 (Kk + 1)).2 p)
    && chainC S D L (startTP S D Kk (L + 1) (tT T0 H) p).2 gs)

theorem rep_pad (S : Nat) (u y z : R) (cs : List (Nat × Nat)) (r p : Nat) (hy : Rep K O S u y cs r)
    (hz : AbsLe K O (cN K p) (K.mul (cN K S) (K.add z (K.neg y)))) : Rep K O S u z cs (r + p) := by
  unfold Rep at *
  have := abs_add K O _ _ _ _ hy hz
  have e : K.add (K.add (K.mul (cN K S) y) (K.neg (evZ K u cs))) (K.mul (cN K S) (K.add z (K.neg y)))
      = K.add (K.mul (cN K S) z) (K.neg (evZ K u cs)) := by lib_ring
  rw [e, ← cN_add] at this; exact this

include h1 in
theorem abs_scaled (S : Nat) (ε : R) (p : Nat) (y z : R) (hε : K.mul (cN K S) ε = cN K p)
    (hlo : O.le y z) (hup : O.le z (K.add y ε)) : AbsLe K O (cN K p) (K.mul (cN K S) (K.add z (K.neg y))) := by
  have pS := SU2CharExp.cN_nn K O h1 S
  have d0 : O.le K.zero (K.add z (K.neg y)) := nn_sub_of_le K O _ _ hlo
  have d1 : O.le K.zero (K.add (K.add y ε) (K.neg z)) := nn_sub_of_le K O _ _ hup
  have m0 := O.mul_nonneg _ _ pS d0
  have m1 := O.mul_nonneg _ _ pS d1
  constructor
  · exact nn_add K O _ _ (by rw [← hε]; exact O.mul_nonneg _ _ pS (by
      have := O.add_le_add _ _ _ _ d0 d1; rw [K.zero_add] at this
      exact nn_eq K O _ _ (by lib_ring) this)) m0
  · rw [← hε]; exact nn_eq K O _ _ (by lib_ring) m1

include h1 h10 in
/-- **One Taylor model certifies an interval of couplings:** if the checker accepts, then for every t with
    |S t − T₀| ≤ H the Migdal flow from the Wilson weight at β = 2t is in Cone(1/16) after #g + 1 steps, forever. -/
theorem cert_modelT (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (S D L Kk T0 H : Nat) (hS : 1 ≤ S) (hH : 1 ≤ H)
    (p : Nat) (gs : List TM) (hc : modelCP S D L Kk T0 H p gs = true) (t ε : R) (hε : K.mul (cN K S) ε = cN K p) (Kk2 : Nat)
    (hlo : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk + 1)) (SU2CharExp.cS K O F t n (Kk2 + 1)))
    (hup : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk2 + 1)) (K.add (SU2CharExp.cS K O F t n (Kk + 1)) ε))
    (ht1 : O.le (cN K T0) (K.add (K.mul (cN K S) t) (cN K H)))
    (ht2 : O.le (K.mul (cN K S) t) (K.add (cN K T0) (cN K H))) :
    ∀ j, ConeBound.Bd K O (pwR K h 4) 0
      (K.one :: mkIt K O F L (WilsonCone.wl K O F t Kk2 (L + 1)).tail (gs.length + 1 + j)) := by
  have ⟨c1, r1⟩ := band _ _ hc
  have ⟨c2, c3⟩ := band _ _ r1
  -- the variable u = (S t − T₀)/H, |u| ≤ 1
  obtain ⟨s, hs⟩ : ∃ s, H = s + 1 := ⟨H - 1, (Nat.succ_pred_eq_of_pos hH).symm⟩
  have nH : cN K H ≠ K.zero := by rw [hs]; exact cN_succ_ne K O h1 h10 s
  have pH := SU2CharExp.cN_nn K O h1 H
  let u := K.mul (K.add (K.mul (cN K S) t) (K.neg (cN K T0))) (F.inv (cN K H))
  have iH := F.inv_pos _ pH nH
  have hu : AbsLe K O K.one u := by
    have a1 := nn_sub_of_le K O _ _ ht1
    have a2 := nn_sub_of_le K O _ _ ht2
    have m1 := O.mul_nonneg _ _ a1 iH
    have m2 := O.mul_nonneg _ _ a2 iH
    have e1 : K.mul (K.add (K.add (K.mul (cN K S) t) (cN K H)) (K.neg (cN K T0))) (F.inv (cN K H)) = K.add K.one u := by
      show _ = K.add K.one (K.mul (K.add (K.mul (cN K S) t) (K.neg (cN K T0))) (F.inv (cN K H)))
      rw [← F.mul_inv _ nH]; lib_ring
    have e2 : K.mul (K.add (K.add (cN K T0) (cN K H)) (K.neg (K.mul (cN K S) t))) (F.inv (cN K H)) = K.add K.one (K.neg u) := by
      show _ = K.add K.one (K.neg (K.mul (K.add (K.mul (cN K S) t) (K.neg (cN K T0))) (F.inv (cN K H))))
      rw [← F.mul_inv _ nH]; lib_ring
    rw [e1] at m1; rw [e2] at m2
    exact ⟨m1, m2⟩
  have hx : Rep K O S u t (tT T0 H).1 (tT T0 H).2 := by
    show AbsLe K O K.zero (K.add (K.mul (cN K S) t) (K.neg (K.add (K.add (cN K T0) (K.neg K.zero))
      (K.mul u (K.add (K.add (cN K H) (K.neg K.zero)) (K.mul u K.zero))))))
    have e : K.mul u (cN K H) = K.add (K.mul (cN K S) t) (K.neg (cN K T0)) := by
      show K.mul (K.mul (K.add (K.mul (cN K S) t) (K.neg (cN K T0))) (F.inv (cN K H))) (cN K H) = _
      rw [K.mul_assoc, K.mul_comm (F.inv _), F.mul_inv _ nH, K.mul_comm, K.one_mul]
    have z : K.add (K.mul (cN K S) t) (K.neg (K.add (K.add (cN K T0) (K.neg K.zero))
        (K.mul u (K.add (K.add (cN K H) (K.neg K.zero)) (K.mul u K.zero))))) = K.zero := by
      rw [show K.mul u (K.add (K.add (cN K H) (K.neg K.zero)) (K.mul u K.zero)) = K.mul u (cN K H) by lib_ring, e]; lib_ring
    rw [z]
    exact ⟨nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero), nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero)⟩
  -- the start
  have pad : ∀ n, (cST S D (tT T0 H) n (Kk + 1)).1 = true →
      Rep K O S u (SU2CharExp.cS K O F t n (Kk2 + 1)) (padT (cST S D (tT T0 H) n (Kk + 1)).2 p).1
        (padT (cST S D (tT T0 H) n (Kk + 1)).2 p).2 := fun n hn =>
    rep_pad K O S u _ _ _ _ p (cST_sound K O F h1 h10 S D hS u t hu _ hx n (Kk + 1) hn)
      (abs_scaled K O h1 S ε p _ _ hε (hlo n) (hup n))
  have hV := lmapB_sound K O S u (fun n => SU2CharExp.cS K O F t n (Kk2 + 1))
    (fun n => ((cST S D (tT T0 H) n (Kk + 1)).1, padT (cST S D (tT T0 H) n (Kk + 1)).2 p)) (fun n hn => pad n hn) 0 (L + 1) c1
  have c0p := pos_sound K O F h1 h10 S hS u _ hu _ (pad 0 (band _ _ c1).1) c2
  have nc0 := c0p.2
  have form : lmap (fun n => SU2CharExp.cS K O F t n (Kk2 + 1)) 0 (L + 1)
      = scaleL K (SU2CharExp.cS K O F t 0 (Kk2 + 1)) (K.one :: (WilsonCone.wl K O F t Kk2 (L + 1)).tail) := by
    show _ = scaleL K _ (K.one :: lmap (fun n => K.mul (SU2CharExp.cS K O F t n (Kk2 + 1)) (F.inv (SU2CharExp.cS K O F t 0 (Kk2 + 1)))) 1 L)
    show SU2CharExp.cS K O F t 0 (Kk2 + 1) :: lmap _ 1 L = K.mul _ K.one :: scaleL K _ (lmap _ 1 L)
    rw [lmap_scale, K.mul_comm _ K.one, K.one_mul]
    congr 1
    exact lmap_ext _ _ (fun n => by rw [K.mul_comm (SU2CharExp.cS K O F t n (Kk2 + 1)), ← K.mul_assoc, F.mul_inv _ nc0, K.one_mul]) 1 L
  rw [form] at hV
  have cb := chain_sound K O F h1 h10 S D L hS u hu h hh h0 gs _ _ _ nc0 hV c3
  intro j
  rw [CertWilson.mkIt_add K O F]
  exact mk_forever16 K O F h1 h10 h hh h0 _ cb L j

end TMCertT

#print axioms TMCertT.cert_modelT
