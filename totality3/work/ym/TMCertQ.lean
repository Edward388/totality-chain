/-
  ym/TMCertQ — T45, G15: the Taylor-model chain checker with a stronger final cone: finalCq q checks
  2^{4qn} W_n ≤ (n+1) W₀, giving Cone(2^{-q}) (q = 4 is TMCert.finalC, Cone(1/16)). Lean 4 core only, no axioms.
-/
import ym.TMCert

namespace TMCertQ

open YMChain SU2Char Signed TMZ TMOpsZ TMChain MigdalCone LinkIntegral Projective ProjMK TMCert

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

def finalCq (q : Nat) (W0 : TM) : Nat → List TM → Bool
  | _, [] => true
  | n, Wn :: Ws => nnT (addT (scaleN (n + 1) W0) (negT (scaleN (2 ^ (q * (4 * n))) Wn))) && finalCq q W0 (n + 1) Ws

include h1 h10 in
theorem finalCq_sound (q : Nat) (S : Nat) (hS : 1 ≤ S) (u : R) (hu : AbsLe K O K.one u) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (w0 : R) (W0 : TM) (hw : Rep K O S u w0 W0.1 W0.2) :
    ∀ (n : Nat) (ws : List R) (Ws : List TM), RepL K O S u ws Ws → AllNN K O ws → finalCq q W0 n Ws = true →
    BdW K O (pwR K h q) w0 n ws
  | _, [], [], _, _, _ => trivial
  | _, [], _ :: _, hr, _, _ => False.elim hr
  | _, _ :: _, [], hr, _, _ => False.elim hr
  | n, c :: ws, Wn :: Ws, hr, hn, hc => by
    have ⟨c2, c3⟩ := band _ _ hc
    have nn := hn.1
    have d := addT_sound K O S u _ _ _ _ (scaleN_sound K O h1 S u w0 (n + 1) W0 hw)
      (negT_sound K O S u _ _ (scaleN_sound K O h1 S u c (2 ^ (q * (4 * n))) Wn hr.1))
    have dn := cancelS K O h1 h10 S hS _ (nn_sound K O h1 S hS h10 u _ hu _ d c2)
    have hp : O.le K.zero (pwR K (pwR K h q) (4 * n)) := by
      rw [Migdal.pw_pw]; exact AreaLower.pw_nn K O h h0 h1 _
    have m := O.mul_nonneg _ _ dn hp
    have tp : K.mul (cN K (2 ^ (q * (4 * n)))) (pwR K (pwR K h q) (4 * n)) = K.one := by
      rw [Migdal.pw_pw]; exact two_pow K h hh _
    have e : K.mul (K.add (K.mul (cN K (n + 1)) w0) (K.neg (K.mul (cN K (2 ^ (q * (4 * n)))) c))) (pwR K (pwR K h q) (4 * n))
        = K.add (K.mul (K.mul (cN K (n + 1)) (pwR K (pwR K h q) (4 * n))) w0) (K.neg (K.mul (K.mul (cN K (2 ^ (q * (4 * n)))) (pwR K (pwR K h q) (4 * n))) c)) := by lib_ring
    rw [e, tp, K.one_mul] at m
    exact ⟨⟨nn, le_of_nn K O _ _ m⟩, finalCq_sound q S hS u hu h hh h0 w0 W0 hw (n + 1) ws Ws hr.2 hn.2 c3⟩

/-! ### the chain -/

def finalAllQ (q : Nat) : List TM → Bool
  | [] => false
  | W0 :: Ws => posT W0 && finalCq q W0 1 Ws

def chainCQ (q S D L : Nat) : List TM → List TM → Bool
  | Vs, [] => (WmT S D L Vs).1 && (headsC S D L Vs && finalAllQ q (WmT S D L Vs).2)
  | Vs, g :: gs => (WmT S D L Vs).1 && (headsC S D L Vs && (posT g
      && ((mulMap S D g (WmT S D L Vs).2).1 && chainCQ q S D L (mulMap S D g (WmT S D L Vs).2).2 gs)))

include h1 h10 in
/-- **Soundness of the chain checker.** -/
theorem chain_soundQ (q S D L : Nat) (hS : 1 ≤ S) (u : R) (hu : AbsLe K O K.one u) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) : ∀ (gs Vs : List TM) (a : List R) (c : R), c ≠ K.zero →
    RepL K O S u (scaleL K c (K.one :: a)) Vs → chainCQ q S D L Vs gs = true →
    ConeBound.Bd K O (pwR K h q) 0 (K.one :: mkIt K O F L a (gs.length + 1)) := by
  intro gs
  induction gs with
  | nil =>
    intro Vs a c hc hV hch
    have ⟨c1, r1⟩ := band _ _ hch
    have ⟨c2, c3⟩ := band _ _ r1
    have hW := WmT_sound K O F h1 h10 S D L hS u hu _ Vs hV c1
    have ⟨hP, hQ⟩ := heads_transfer K L c _ (heads_sound K O F h1 h10 S D L hS u hu _ Vs hV c2).1
      (heads_sound K O F h1 h10 S D L hS u hu _ Vs hV c2).2
    obtain ⟨κ, hκ⟩ := mk_proj K O F h10 L a hP hQ c hc
    have hm1 := mk_head1 K O F h10 L a hP hQ
    have hNN : AllNN K O (Wm K O F L (scaleL K c (K.one :: a))) := decM_nn K O F h1 h10 0 _
    generalize hWv : Wm K O F L (scaleL K c (K.one :: a)) = W at hW hκ hNN
    generalize hWs : (WmT S D L Vs).2 = Ws at hW c3
    cases W with
    | nil => cases Ws with
      | nil => exact Bool.noConfusion c3
      | cons _ _ => exact False.elim hW
    | cons w0 ws =>
      cases Ws with
      | nil => exact False.elim hW
      | cons W0 Ws' =>
        have ⟨f1, f2⟩ := band _ _ c3
        have ⟨pw0, nw0⟩ := pos_sound K O F h1 h10 S hS u w0 hu W0 hW.1 f1
        have bw := finalCq_sound K O h1 h10 q S hS u hu h hh h0 w0 W0 hW.1 1 ws Ws' hW.2 hNN.2 f2
        have e := hm1.symm.trans hκ
        have kw : K.one = K.mul κ w0 := (List.cons.inj e).1
        have κi : κ = F.inv w0 := SU2CharExp.inv_uniq K O F w0 κ nw0 (by rw [K.mul_comm]; exact kw.symm)
        have κp : O.le K.zero κ := by rw [κi]; exact F.inv_pos _ pw0 nw0
        have b0 : BdW K O (pwR K h q) w0 0 (w0 :: ws) := by
          refine ⟨⟨pw0, ?_⟩, bw⟩
          show O.le w0 (K.mul (K.mul (cN K 1) K.one) w0)
          rw [SU2CharExp.cN_one, K.one_mul, K.one_mul]; exact O.le_refl w0
        have bd := bd_scale K O (pwR K h q) κ w0 κp kw.symm 0 (w0 :: ws) b0
        rw [← hκ, hm1] at bd
        exact bd
  | cons g gs ih =>
    intro Vs a c hc hV hch
    have ⟨c1, r1⟩ := band _ _ hch
    have ⟨c2, r2⟩ := band _ _ r1
    have ⟨c3, r3⟩ := band _ _ r2
    have ⟨c4, c5⟩ := band _ _ r3
    have hW := WmT_sound K O F h1 h10 S D L hS u hu _ Vs hV c1
    have ⟨hP, hQ⟩ := heads_transfer K L c _ (heads_sound K O F h1 h10 S D L hS u hu _ Vs hV c2).1
      (heads_sound K O F h1 h10 S D L hS u hu _ Vs hV c2).2
    obtain ⟨κ, hκ⟩ := mk_proj K O F h10 L a hP hQ c hc
    have hm1 := mk_head1 K O F h10 L a hP hQ
    have ⟨pγ, nγ⟩ := pos_sound K O F h1 h10 S hS u _ hu g (gv_rep K O F h1 h10 S hS u g) c3
    have hV' := mulMap_sound K O h1 h10 S D hS u _ hu g (gv_rep K O F h1 h10 S hS u g) _ _ hW c4
    -- κ ≠ 0 from the head
    have hd : ∃ w0 ws, Wm K O F L (scaleL K c (K.one :: a)) = w0 :: ws := ⟨_, _, rfl⟩
    obtain ⟨w0, ws, hw⟩ := hd
    have e := hm1.symm.trans hκ
    rw [hw] at e
    have kw : K.one = K.mul κ w0 := (List.cons.inj e).1
    have nκ : κ ≠ K.zero := fun z => by rw [z, K.mul_comm, DetChain.mul_zero] at kw; exact h10 kw
    have Wform : Wm K O F L (scaleL K c (K.one :: a)) = scaleL K (F.inv κ) (K.one :: (mk K O F L a).tail) := by
      rw [← hm1, hκ, scale_scaleL, K.mul_comm, F.mul_inv _ nκ, scaleL_one]
    rw [Wform, scale_scaleL] at hV'
    have nc : K.mul (gv K O F S u g) (F.inv κ) ≠ K.zero := mul_ne K O F _ _ nγ (inv_ne K O F h10 _ nκ)
    have r := ih _ (mk K O F L a).tail _ nc hV' c5
    rw [← CertSound.mkIt_shift] at r
    exact r

/-! ### the Wilson start -/

end TMCertQ

#print axioms TMCertQ.finalCq_sound
#print axioms TMCertQ.chain_soundQ
