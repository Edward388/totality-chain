/-
  ym/TMCert — T45, B1q middle range, Taylor-model route step 5: the certificate checker and its soundness.

    pos_sound        a model with head > remainder + tail + 1/S represents a positive number
    mulMap           rescaling a list by a model g (the polynomial g ≈ 1/W₀ of the generator)
    finalC           W_n ≥ 0 and 2^{16n} W_n ≤ (n+1) W₀  ⇒  BdW (1/16)
    chainC           steps V ← g·Wm(V), head checks, final check
    chain_sound      chainC = true for models of a multiple of 1 :: a  ⇒  1 :: mkIt a (#steps) ∈ Cone(1/16)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.TMChain
import ym.QuatUnit

namespace TMCert

open YMChain SU2Char Signed TMZ TMOpsZ TMChain MigdalCone LinkIntegral Projective ProjMK

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

def eT : TM := ([(1, 0)], 0)

include h1 h10 in
theorem eT_sound (S : Nat) (hS : 1 ≤ S) (u : R) : Rep K O S u (F.inv (cN K S)) eT.1 eT.2 := by
  obtain ⟨s, hs⟩ : ∃ s, S = s + 1 := ⟨S - 1, (Nat.succ_pred_eq_of_pos hS).symm⟩
  have nS : cN K S ≠ K.zero := by rw [hs]; exact cN_succ_ne K O h1 h10 s
  show AbsLe K O K.zero (K.add (K.mul (cN K S) (F.inv (cN K S))) (K.neg (K.add (K.add (cN K 1) (K.neg K.zero)) (K.mul u K.zero))))
  rw [F.mul_inv _ nS, SU2CharExp.cN_one]
  exact ⟨nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero), nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero)⟩

def posT (x : TM) : Bool := nnT (addT x (negT eT))

include h1 h10 in
theorem one_le_zero_false (h : O.le K.zero (K.neg K.one)) : False := by
  have := O.add_le_add _ _ _ _ h (O.le_refl K.one)
  rw [K.zero_add, K.add_comm, K.add_neg] at this
  exact h10 (O.le_antisymm _ _ this h1)

include F h1 h10 in
theorem pos_sound (S : Nat) (hS : 1 ≤ S) (u a : R) (hu : AbsLe K O K.one u) (x : TM) (hx : Rep K O S u a x.1 x.2)
    (hc : posT x = true) : O.le K.zero a ∧ a ≠ K.zero := by
  obtain ⟨s, hs⟩ : ∃ s, S = s + 1 := ⟨S - 1, (Nat.succ_pred_eq_of_pos hS).symm⟩
  have nS : cN K S ≠ K.zero := by rw [hs]; exact cN_succ_ne K O h1 h10 s
  have pS := SU2CharExp.cN_nn K O h1 S
  have r := addT_sound K O S u _ _ _ _ hx (negT_sound K O S u _ eT (eT_sound K O F h1 h10 S hS u))
  have n := nn_sound K O h1 S hS h10 u _ hu _ r hc
  have e : K.mul (cN K S) (K.add a (K.neg (F.inv (cN K S)))) = K.add (K.mul (cN K S) a) (K.neg K.one) := by
    rw [← F.mul_inv _ nS]; lib_ring
  rw [e] at n
  have Sa : O.le K.zero (K.mul (cN K S) a) := by
    have := nn_add K O _ _ n h1; exact nn_eq K O _ _ (by lib_ring) this
  constructor
  · apply O.pos_cancel _ _ _ pS nS
    rw [K.mul_comm K.zero, DetChain.mul_zero, K.mul_comm]; exact Sa
  · intro a0
    rw [a0, DetChain.mul_zero, K.zero_add] at n
    exact one_le_zero_false K O h1 h10 n

/-! ### rescaling by a model -/

def mulMap (S D : Nat) (g : TM) : List TM → Bool × List TM
  | [] => (true, [])
  | W :: Ws => ((mulT S D g W).1 && (mulMap S D g Ws).1, (mulT S D g W).2 :: (mulMap S D g Ws).2)

include h1 h10 in
theorem mulMap_sound (S D : Nat) (hS : 1 ≤ S) (u γ : R) (hu : AbsLe K O K.one u) (g : TM) (hg : Rep K O S u γ g.1 g.2) :
    ∀ (w : List R) (Ws : List TM), RepL K O S u w Ws → (mulMap S D g Ws).1 = true →
    RepL K O S u (scaleL K γ w) (mulMap S D g Ws).2
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], h, _ => False.elim h
  | x :: w, W :: Ws, h, hc => by
    have ⟨c1, c2⟩ := band _ _ hc
    exact ⟨mulT_sound K O h1 h10 S D hS u γ x hu g W hg h.1 c1, mulMap_sound S D hS u γ hu g hg w Ws h.2 c2⟩

/-! ### the final cone check -/

def finalC (W0 : TM) : Nat → List TM → Bool
  | _, [] => true
  | n, Wn :: Ws => nnT (addT (scaleN (n + 1) W0) (negT (scaleN (2 ^ (16 * n)) Wn))) && finalC W0 (n + 1) Ws

def AllNN : List R → Prop
  | [] => True
  | x :: l => O.le K.zero x ∧ AllNN l

include F h1 h10 in
/-- the entries of a decimated list are nonnegative (fourth powers times positive constants) -/
theorem decM_nn : ∀ (m : Nat) (a : List R), AllNN K O (decM K O F m a)
  | _, [] => trivial
  | m, c :: a => by
    refine ⟨?_, decM_nn (m + 1) a⟩
    have p4 : O.le K.zero (pwR K c 4) := by
      have := QuatUnit.sq_nn K O (K.mul c c)
      rw [show K.mul (K.mul c c) (K.mul c c) = pwR K c 4 by show _ = K.mul (K.mul (K.mul (K.mul K.one c) c) c) c; lib_ring] at this
      exact this
    have ⟨pk, nk⟩ := SU2CharExp.pos_of_ge_one K O h1 h10 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have p3 := AreaLower.pw_nn K O _ (F.inv_pos _ pk nk) h1 3
    exact O.mul_nonneg _ _ p4 p3

theorem two_pow (h : R) (hh : K.add h h = K.one) : ∀ k, K.mul (cN K (2 ^ k)) (pwR K h k) = K.one
  | 0 => by show K.mul (cN K 1) K.one = K.one; rw [SU2CharExp.cN_one, K.one_mul]
  | k + 1 => by
    show K.mul (cN K (2 ^ k * 2)) (K.mul (pwR K h k) h) = K.one
    rw [SU2CharExp.cN_mul]
    have c2 : cN K 2 = K.add K.one (K.add K.one K.zero) := rfl
    have e : K.mul (K.mul (cN K (2 ^ k)) (cN K 2)) (K.mul (pwR K h k) h) = K.mul (K.mul (cN K (2 ^ k)) (pwR K h k)) (K.mul (cN K 2) h) := by lib_ring
    rw [e, two_pow h hh k, c2, K.one_mul]
    rw [show K.mul (K.add K.one (K.add K.one K.zero)) h = K.add h h by lib_ring, hh]

theorem le_of_nn (a b : R) (h : O.le K.zero (K.add b (K.neg a))) : O.le a b := by
  have := O.add_le_add _ _ _ _ h (O.le_refl a)
  rw [K.zero_add, show K.add (K.add b (K.neg a)) a = b by lib_ring] at this; exact this

include h1 h10 in
theorem cancelS (S : Nat) (hS : 1 ≤ S) (a : R) (h : O.le K.zero (K.mul (cN K S) a)) : O.le K.zero a := by
  obtain ⟨s, hs⟩ : ∃ s, S = s + 1 := ⟨S - 1, (Nat.succ_pred_eq_of_pos hS).symm⟩
  have nS : cN K S ≠ K.zero := by rw [hs]; exact cN_succ_ne K O h1 h10 s
  apply O.pos_cancel _ _ _ (SU2CharExp.cN_nn K O h1 S) nS
  rw [K.mul_comm K.zero, DetChain.mul_zero, K.mul_comm]; exact h

include h1 h10 in
theorem finalC_sound (S : Nat) (hS : 1 ≤ S) (u : R) (hu : AbsLe K O K.one u) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (w0 : R) (W0 : TM) (hw : Rep K O S u w0 W0.1 W0.2) :
    ∀ (n : Nat) (ws : List R) (Ws : List TM), RepL K O S u ws Ws → AllNN K O ws → finalC W0 n Ws = true →
    BdW K O (pwR K h 4) w0 n ws
  | _, [], [], _, _, _ => trivial
  | _, [], _ :: _, hr, _, _ => False.elim hr
  | _, _ :: _, [], hr, _, _ => False.elim hr
  | n, c :: ws, Wn :: Ws, hr, hn, hc => by
    have ⟨c2, c3⟩ := band _ _ hc
    have nn := hn.1
    have d := addT_sound K O S u _ _ _ _ (scaleN_sound K O h1 S u w0 (n + 1) W0 hw)
      (negT_sound K O S u _ _ (scaleN_sound K O h1 S u c (2 ^ (16 * n)) Wn hr.1))
    have dn := cancelS K O h1 h10 S hS _ (nn_sound K O h1 S hS h10 u _ hu _ d c2)
    have hp : O.le K.zero (pwR K (pwR K h 4) (4 * n)) := by
      rw [Migdal.pw_pw]; exact AreaLower.pw_nn K O h h0 h1 _
    have m := O.mul_nonneg _ _ dn hp
    have tp : K.mul (cN K (2 ^ (16 * n))) (pwR K (pwR K h 4) (4 * n)) = K.one := by
      rw [Migdal.pw_pw, show 4 * (4 * n) = 16 * n by lib_nat]; exact two_pow K h hh _
    have e : K.mul (K.add (K.mul (cN K (n + 1)) w0) (K.neg (K.mul (cN K (2 ^ (16 * n))) c))) (pwR K (pwR K h 4) (4 * n))
        = K.add (K.mul (K.mul (cN K (n + 1)) (pwR K (pwR K h 4) (4 * n))) w0) (K.neg (K.mul (K.mul (cN K (2 ^ (16 * n))) (pwR K (pwR K h 4) (4 * n))) c)) := by lib_ring
    rw [e, tp, K.one_mul] at m
    exact ⟨⟨nn, le_of_nn K O _ _ m⟩, finalC_sound S hS u hu h hh h0 w0 W0 hw (n + 1) ws Ws hr.2 hn.2 c3⟩

/-! ### the chain -/

def headsC (S D L : Nat) (Vs : List TM) : Bool :=
  (cgcT S D Vs Vs 0).1 && (posT (cgcT S D Vs Vs 0).2 && ((cgPT S D Vs Vs (L + 1)).1
    && ((cgcT S D (cgPT S D Vs Vs (L + 1)).2 (cgPT S D Vs Vs (L + 1)).2 0).1
    && posT (cgcT S D (cgPT S D Vs Vs (L + 1)).2 (cgPT S D Vs Vs (L + 1)).2 0).2)))

include F h1 h10 in
theorem heads_sound (S D L : Nat) (hS : 1 ≤ S) (u : R) (hu : AbsLe K O K.one u) (V : List R) (Vs : List TM)
    (hV : RepL K O S u V Vs) (hc : headsC S D L Vs = true) :
    cgc K V V 0 ≠ K.zero ∧ cgc K (cgP K V V (L + 1)) (cgP K V V (L + 1)) 0 ≠ K.zero := by
  have ⟨c1, r1⟩ := band _ _ hc
  have ⟨c2, r2⟩ := band _ _ r1
  have ⟨c3, r3⟩ := band _ _ r2
  have ⟨c4, c5⟩ := band _ _ r3
  have p0 := cgcT_sound K O h1 h10 S D hS u hu V V Vs Vs hV hV 0 c1
  have P := cgPT_sound K O h1 h10 S D hS u hu V V Vs Vs hV hV (L + 1) c3
  have q0 := cgcT_sound K O h1 h10 S D hS u hu _ _ _ _ P P 0 c4
  exact ⟨(pos_sound K O F h1 h10 S hS u _ hu _ p0 c2).2, (pos_sound K O F h1 h10 S hS u _ hu _ q0 c5).2⟩

theorem ne_of_mul (x y : R) (h : K.mul x y ≠ K.zero) : y ≠ K.zero := by
  intro e; rw [e, DetChain.mul_zero] at h; exact h rfl

theorem heads_transfer (L : Nat) (c : R) (v : List R) (hP : cgc K (scaleL K c v) (scaleL K c v) 0 ≠ K.zero)
    (hQ : cgc K (cgP K (scaleL K c v) (scaleL K c v) (L + 1)) (cgP K (scaleL K c v) (scaleL K c v) (L + 1)) 0 ≠ K.zero) :
    cgc K v v 0 ≠ K.zero ∧ cgc K (cgP K v v (L + 1)) (cgP K v v (L + 1)) 0 ≠ K.zero := by
  rw [cgc_scale] at hP
  rw [cgP_scale, cgc_scale] at hQ
  exact ⟨ne_of_mul K _ _ hP, ne_of_mul K _ _ hQ⟩

def finalAll : List TM → Bool
  | [] => false
  | W0 :: Ws => posT W0 && finalC W0 1 Ws

def chainC (S D L : Nat) : List TM → List TM → Bool
  | Vs, [] => (WmT S D L Vs).1 && (headsC S D L Vs && finalAll (WmT S D L Vs).2)
  | Vs, g :: gs => (WmT S D L Vs).1 && (headsC S D L Vs && (posT g
      && ((mulMap S D g (WmT S D L Vs).2).1 && chainC S D L (mulMap S D g (WmT S D L Vs).2).2 gs)))

theorem scaleL_one : ∀ a : List R, scaleL K K.one a = a
  | [] => rfl
  | x :: a => by show K.mul K.one x :: scaleL K K.one a = x :: a; rw [K.one_mul, scaleL_one a]

/-- the value of a rescaling polynomial -/
def gv (S : Nat) (u : R) (g : TM) : R := K.mul (F.inv (cN K S)) (evZ K u g.1)

include h1 h10 in
theorem gv_rep (S : Nat) (hS : 1 ≤ S) (u : R) (g : TM) : Rep K O S u (gv K O F S u g) g.1 g.2 := by
  obtain ⟨s, hs⟩ : ∃ s, S = s + 1 := ⟨S - 1, (Nat.succ_pred_eq_of_pos hS).symm⟩
  have nS : cN K S ≠ K.zero := by rw [hs]; exact cN_succ_ne K O h1 h10 s
  have pr := SU2CharExp.cN_nn K O h1 g.2
  show AbsLe K O (cN K g.2) (K.add (K.mul (cN K S) (K.mul (F.inv (cN K S)) (evZ K u g.1))) (K.neg (evZ K u g.1)))
  rw [← K.mul_assoc, F.mul_inv _ nS, K.one_mul]
  exact ⟨nn_eq K O _ _ (by lib_ring) pr, nn_eq K O _ _ (by lib_ring) pr⟩

include h1 h10 in
/-- **Soundness of the chain checker.** -/
theorem chain_sound (S D L : Nat) (hS : 1 ≤ S) (u : R) (hu : AbsLe K O K.one u) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) : ∀ (gs Vs : List TM) (a : List R) (c : R), c ≠ K.zero →
    RepL K O S u (scaleL K c (K.one :: a)) Vs → chainC S D L Vs gs = true →
    ConeBound.Bd K O (pwR K h 4) 0 (K.one :: mkIt K O F L a (gs.length + 1)) := by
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
        have bw := finalC_sound K O h1 h10 S hS u hu h hh h0 w0 W0 hW.1 1 ws Ws' hW.2 hNN.2 f2
        have e := hm1.symm.trans hκ
        have kw : K.one = K.mul κ w0 := (List.cons.inj e).1
        have κi : κ = F.inv w0 := SU2CharExp.inv_uniq K O F w0 κ nw0 (by rw [K.mul_comm]; exact kw.symm)
        have κp : O.le K.zero κ := by rw [κi]; exact F.inv_pos _ pw0 nw0
        have b0 : BdW K O (pwR K h 4) w0 0 (w0 :: ws) := by
          refine ⟨⟨pw0, ?_⟩, bw⟩
          show O.le w0 (K.mul (K.mul (cN K 1) K.one) w0)
          rw [SU2CharExp.cN_one, K.one_mul, K.one_mul]; exact O.le_refl w0
        have bd := bd_scale K O (pwR K h 4) κ w0 κp kw.symm 0 (w0 :: ws) b0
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

def tT (T0 H : Nat) : TM := ([(T0, 0), (H, 0)], 0)

def wChk (S D : Nat) (x : TM) (m : Nat) : Bool :=
  (pwT S D x m).1 && (invChk S (SU2CharExp.fact m) (S / SU2CharExp.fact m)
    && (mulT S D (pwT S D x m).2 (invT (S / SU2CharExp.fact m))).1)

def wT (S D : Nat) (x : TM) (m : Nat) : TM := (mulT S D (pwT S D x m).2 (invT (S / SU2CharExp.fact m))).2

include h1 h10 in
theorem wT_sound (S D : Nat) (hS : 1 ≤ S) (u t : R) (hu : AbsLe K O K.one u) (x : TM) (hx : Rep K O S u t x.1 x.2)
    (m : Nat) (hc : wChk S D x m = true) : Rep K O S u (SU2CharExp.w K O F t m) (wT S D x m).1 (wT S D x m).2 := by
  have ⟨c1, r1⟩ := band _ _ hc
  have ⟨c2, c3⟩ := band _ _ r1
  exact mulT_sound K O h1 h10 S D hS u _ _ hu _ _ (pwT_sound K O h1 h10 S D hS u t hu x hx m c1)
    (invT_sound K O F h1 h10 S _ _ u c2) c3

def cST (S D : Nat) (x : TM) (n : Nat) : Nat → Bool × TM
  | 0 => (true, zT)
  | k + 1 => ((cST S D x n k).1 && wChk S D x (n + 2 * k),
      addT (cST S D x n k).2 (scaleN (SU2Haar.P (n + 2 * k) 0 n) (wT S D x (n + 2 * k))))

include h1 h10 in
theorem cST_sound (S D : Nat) (hS : 1 ≤ S) (u t : R) (hu : AbsLe K O K.one u) (x : TM) (hx : Rep K O S u t x.1 x.2) (n : Nat) :
    ∀ k, (cST S D x n k).1 = true → Rep K O S u (SU2CharExp.cS K O F t n k) (cST S D x n k).2.1 (cST S D x n k).2.2
  | 0, _ => zT_sound K O S u
  | k + 1, hc => by
    have ⟨c1, c2⟩ := band _ _ hc
    have sc := scaleN_sound K O h1 S u _ (SU2Haar.P (n + 2 * k) 0 n) _ (wT_sound K O F h1 h10 S D hS u t hu x hx _ c2)
    rw [K.mul_comm] at sc
    exact addT_sound K O S u _ _ _ _ (cST_sound S D hS u t hu x hx n k c1) sc

def startT (S D Kk L : Nat) (x : TM) : Bool × List TM := lmapB (fun n => cST S D x n (Kk + 1)) 0 L

def modelC (S D L Kk T0 H : Nat) (gs : List TM) : Bool :=
  (startT S D Kk (L + 1) (tT T0 H)).1 && (posT (cST S D (tT T0 H) 0 (Kk + 1)).2
    && chainC S D L (startT S D Kk (L + 1) (tT T0 H)).2 gs)

theorem lmap_scale (c : R) (f : Nat → R) : ∀ m L, scaleL K c (lmap f m L) = lmap (fun n => K.mul c (f n)) m L
  | _, 0 => rfl
  | m, L + 1 => by
    show K.mul c (f m) :: scaleL K c (lmap f (m + 1) L) = K.mul c (f m) :: lmap _ (m + 1) L
    rw [lmap_scale c f (m + 1) L]

include h1 h10 in
/-- **One Taylor model certifies an interval of couplings:** if the checker accepts, then for every t with
    |S t − T₀| ≤ H the Migdal flow from the Wilson weight at β = 2t is in Cone(1/16) after #g + 1 steps, forever. -/
theorem cert_model (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (S D L Kk T0 H : Nat) (hS : 1 ≤ S) (hH : 1 ≤ H)
    (gs : List TM) (hc : modelC S D L Kk T0 H gs = true) (t : R)
    (ht1 : O.le (cN K T0) (K.add (K.mul (cN K S) t) (cN K H)))
    (ht2 : O.le (K.mul (cN K S) t) (K.add (cN K T0) (cN K H))) :
    ∀ j, ConeBound.Bd K O (pwR K h 4) 0
      (K.one :: mkIt K O F L (WilsonCone.wl K O F t Kk (L + 1)).tail (gs.length + 1 + j)) := by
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
  have hV := lmapB_sound K O S u _ _ (fun n hn => cST_sound K O F h1 h10 S D hS u t hu _ hx n (Kk + 1) hn) 0 (L + 1) c1
  have c0p := pos_sound K O F h1 h10 S hS u _ hu _ (cST_sound K O F h1 h10 S D hS u t hu _ hx 0 (Kk + 1) (band _ _ c1).1) c2
  have nc0 := c0p.2
  have form : lmap (fun n => SU2CharExp.cS K O F t n (Kk + 1)) 0 (L + 1)
      = scaleL K (SU2CharExp.cS K O F t 0 (Kk + 1)) (K.one :: (WilsonCone.wl K O F t Kk (L + 1)).tail) := by
    show _ = scaleL K _ (K.one :: lmap (fun n => K.mul (SU2CharExp.cS K O F t n (Kk + 1)) (F.inv (SU2CharExp.cS K O F t 0 (Kk + 1)))) 1 L)
    show SU2CharExp.cS K O F t 0 (Kk + 1) :: lmap _ 1 L = K.mul _ K.one :: scaleL K _ (lmap _ 1 L)
    rw [lmap_scale, K.mul_comm _ K.one, K.one_mul]
    congr 1
    exact lmap_ext _ _ (fun n => by rw [K.mul_comm (SU2CharExp.cS K O F t n (Kk + 1)), ← K.mul_assoc, F.mul_inv _ nc0, K.one_mul]) 1 L
  rw [form] at hV
  have cb := chain_sound K O F h1 h10 S D L hS u hu h hh h0 gs _ _ _ nc0 hV c3
  intro j
  rw [CertWilson.mkIt_add K O F]
  exact mk_forever16 K O F h1 h10 h hh h0 _ cb L j

end TMCert

#print axioms TMCert.pos_sound
#print axioms TMCert.finalC_sound
#print axioms TMCert.chain_sound
#print axioms TMCert.cert_model
