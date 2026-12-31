/-
  lib/acc/AccCircAF2.lean — T46 shared library, P vs NP cell 5' (round 1596, route F12 step 3): the layered-circuit
  translation of AccCircAF with zero weights skipped in the zero test, and the three shape facts Smolensky's bound
  (AccF3Lower.smol_lower) asks for. With input literals lit t (depth ≤ 1) carrying z t:
    circ_af2   the formula (tr2 L (inpL lit)).1 o computes [upG L (bI ∘ z) o ≡ 1 mod 3]
    mp_tr2     every MOD gate of the formulas has modulus 3 (ModP3)
    fk_tr2     every AND/OR gate has fan-in ≤ K when K ≥ 6 and K bounds every layer's input range (FanK K)
    dp_tr2     the depth is at most d + 3·(number of layers) when the inputs have depth ≤ d, 1 ≤ d.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCircAF
import lib.acc.AccEwAF4
import lib.acc.AccF3Ap

namespace LibAccCircAF2
open Found.Pnp815 LibMod LibAccPnpBridge LibAccGateAF LibAccCircAF
open LibAccDep2Sep (gsum)
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (bI)
open LibAccW5SplitG (layG upG gok AccG)
open LibAccF3Ap (ModP3 ModP3L)
open LibAccEwAF3 (FanK FanKL lenL)
open LibAccEwAF4 (max_l max_r max_le)

/-- the inputs with nonzero weight (zero weights skipped). -/
def nzL2 (en : Nat → AF) (w : Nat → Nat) : Nat → AFL
  | 0 => .nil
  | N + 1 => match Nat.beq (w N) 0 with
    | true => nzL2 en w N
    | false => .cons (en N) (nzL2 en w N)

theorem any_nzL2 (x : Nat → Bool) (en : Nat → AF) (w v : Nat → Nat) : ∀ N,
    (∀ t, t < N → evA x (en t) = !(Nat.beq (v t) 0)) →
    anyA x (nzL2 en w N) = !(Nat.beq (gsum (fun t => w t * v t) N) 0)
  | 0, _ => rfl
  | N + 1, hN => by
    have ih := any_nzL2 x en w v N (fun t ht => hN t (Nat.lt_succ_of_lt ht))
    show anyA x (match Nat.beq (w N) 0 with | true => nzL2 en w N | false => .cons (en N) (nzL2 en w N)) =
      !(Nat.beq (gsum (fun t => w t * v t) N + w N * v N) 0)
    rw [beq_add0, beq_mul0]
    cases Nat.beq (w N) 0 with
    | true =>
      show anyA x (nzL2 en w N) = !(Nat.beq (gsum (fun t => w t * v t) N) 0 && (true || Nat.beq (v N) 0))
      rw [ih]; cases Nat.beq (gsum (fun t => w t * v t) N) 0 <;> rfl
    | false =>
      show (evA x (en N) || anyA x (nzL2 en w N)) =
        !(Nat.beq (gsum (fun t => w t * v t) N) 0 && (false || Nat.beq (v N) 0))
      rw [hN N (Nat.lt_succ_self N), ih]
      cases Nat.beq (gsum (fun t => w t * v t) N) 0 <;> cases Nat.beq (v N) 0 <;> rfl

def zT2 (en : Nat → AF) (w : Nat → Nat) (N : Nat) : AF := .neg (.orG (nzL2 en w N))

theorem zero_test2 (x : Nat → Bool) (en : Nat → AF) (w v : Nat → Nat) (N : Nat)
    (hN : ∀ t, t < N → evA x (en t) = !(Nat.beq (v t) 0)) :
    evA x (zT2 en w N) = Nat.beq (gsum (fun t => w t * v t) N) 0 := by
  show (!(anyA x (nzL2 en w N))) = _
  rw [any_nzL2 x en w v N hN]
  cases Nat.beq (gsum (fun t => w t * v t) N) 0 <;> rfl

def gF2 (P : Nat → Bool) (g : Nat → Bool → Nat) (e1 e2 en : Nat → AF) (w : Nat → Nat) (N : Nat) : AF :=
  oF P g (sT e1 e2 w N 0) (sT e1 e2 w N 1) (sT e1 e2 w N 2) (zT2 en w N)

theorem gate_af2 (x : Nat → Bool) (P : Nat → Bool) (g : Nat → Bool → Nat) (e1 e2 en : Nat → AF) (w v : Nat → Nat)
    (N : Nat) (hN : ∀ t, t < N → evA x (e1 t) = Nat.beq (md 3 (v t)) 1 ∧ evA x (e2 t) = Nat.beq (md 3 (v t)) 2 ∧
      evA x (en t) = !(Nat.beq (v t) 0)) :
    evA x (gF2 P g e1 e2 en w N) =
      P (g (md 3 (gsum (fun t => w t * v t) N)) (Nat.beq (gsum (fun t => w t * v t) N) 0)) := by
  have h12 : ∀ t, t < N → evA x (e1 t) = Nat.beq (md 3 (v t)) 1 ∧ evA x (e2 t) = Nat.beq (md 3 (v t)) 2 :=
    fun t ht => ⟨(hN t ht).1, (hN t ht).2.1⟩
  have hz := zero_test2 x en w v N (fun t ht => (hN t ht).2.2)
  show evA x (oF P g (sT e1 e2 w N 0) (sT e1 e2 w N 1) (sT e1 e2 w N 2) (zT2 en w N)) = _
  rw [ev_oF x P g _ _ _ _ _ (md_lt (Nat.zero_lt_succ 2) _) (sum_test x e1 e2 w v N 0 (Nat.zero_lt_succ 2) h12)
    (sum_test x e1 e2 w v N 1 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) h12)
    (sum_test x e1 e2 w v N 2 (Nat.lt_succ_self 2) h12), hz]

abbrev Tri := (Nat → AF) × (Nat → AF) × (Nat → AF)

def trL2 (R : Nat) (w h : Nat → Nat → Nat) (c : Tri) : Tri :=
  (fun i => gF2 P1 (gg (h i)) c.1 c.2.1 c.2.2 (w i) R, fun i => gF2 P2 (gg (h i)) c.1 c.2.1 c.2.2 (w i) R,
    fun i => gF2 Pn (gg (h i)) c.1 c.2.1 c.2.2 (w i) R)

def tr2 : List (Lay × Nat) → Tri → Tri
  | [], c => c
  | ((R, w, h), _) :: L, c => tr2 L (trL2 R w h c)

theorem trL2_carry (x : Nat → Bool) (R Kp K : Nat) (w h : Nat → Nat → Nat) (c : Tri) (v : Nat → Nat)
    (hR : R ≤ Kp) (hG : ∀ i, i < K → AccG 3 (h i)) (hc : Carry x c v Kp) : Carry x (trL2 R w h c) (layG R w h v) K := by
  intro i hi
  have hN : ∀ t, t < R → evA x (c.1 t) = Nat.beq (md 3 (v t)) 1 ∧ evA x (c.2.1 t) = Nat.beq (md 3 (v t)) 2 ∧
      evA x (c.2.2 t) = !(Nat.beq (v t) 0) := fun t ht => hc t (Nat.lt_of_lt_of_le ht hR)
  have e : layG R w h v i = gg (h i) (md 3 (gsum (fun t => w i t * v t) R))
      (Nat.beq (gsum (fun t => w i t * v t) R) 0) := gg_spec (h i) (hG i hi) _
  rw [e]
  exact ⟨gate_af2 x P1 (gg (h i)) c.1 c.2.1 c.2.2 (w i) v R hN, gate_af2 x P2 (gg (h i)) c.1 c.2.1 c.2.2 (w i) v R hN,
    gate_af2 x Pn (gg (h i)) c.1 c.2.1 c.2.2 (w i) v R hN⟩

theorem tr2_carry (x : Nat → Bool) : ∀ (L : List (Lay × Nat)) (Kp : Nat) (c : Tri) (v : Nat → Nat),
    okC Kp L → gok (AccG 3) L → Carry x c v Kp → Carry x (tr2 L c) (upG (strip L) v) (lastK Kp L)
  | [], _, _, _, _, _, hc => hc
  | ((R, w, h), K) :: L, _, c, v, hok, hg, hc =>
    tr2_carry x L K (trL2 R w h c) (layG R w h v) hok.2.2 hg.2 (trL2_carry x R _ K w h c v hok.2.1 hg.1 hc)

/-- input literals as carriers. -/
def inpL (lit : Nat → AF) : Tri := (lit, fun _ => ffF, lit)

theorem inpL_carry (x : Nat → Bool) (lit : Nat → AF) (z : Nat → Bool) (hl : ∀ t, evA x (lit t) = z t) (K : Nat) :
    Carry x (inpL lit) (fun t => bI (z t)) K := by
  intro t _
  show evA x (lit t) = Nat.beq (md 3 (bI (z t))) 1 ∧ false = Nat.beq (md 3 (bI (z t))) 2 ∧
    evA x (lit t) = !(Nat.beq (bI (z t)) 0)
  rw [hl t]
  cases z t <;> exact ⟨rfl, rfl, rfl⟩

/-- **the circuit as formulas over literal inputs.** -/
theorem circ_af2 (N : Nat) (L : List (Lay × Nat)) (hok : okC N L) (hg : gok (AccG 3) L) (x : Nat → Bool)
    (lit : Nat → AF) (z : Nat → Bool) (hl : ∀ t, evA x (lit t) = z t) (o : Nat) (ho : o < lastK N L) :
    evA x ((tr2 L (inpL lit)).1 o) = Nat.beq (md 3 (upG (strip L) (fun t => bI (z t)) o)) 1 :=
  (tr2_carry x L N (inpL lit) (fun t => bI (z t)) hok hg (inpL_carry x lit z hl N) o ho).1

/-! ## MOD gates of modulus 3 -/

theorem mp_ttF : ModP3 ttF := True.intro
theorem mp_ffF : ModP3 ffF := True.intro
theorem mp_cB (b : Bool) : ModP3 (cB b) := by cases b <;> exact True.intro

theorem mp_repc (f : AF) (hf : ModP3 f) : ∀ k l, ModP3L l → ModP3L (repc f k l)
  | 0, _, hl => hl
  | k + 1, l, hl => ⟨hf, mp_repc f hf k l hl⟩

theorem mp_cntL (e1 e2 : Nat → AF) (w : Nat → Nat) (h1 : ∀ t, ModP3 (e1 t)) (h2 : ∀ t, ModP3 (e2 t)) :
    ∀ N, ModP3L (cntL e1 e2 w N)
  | 0 => True.intro
  | N + 1 => mp_repc _ (h1 N) _ _ (mp_repc _ (h2 N) _ _ (mp_cntL e1 e2 w h1 h2 N))

theorem mp_sT (e1 e2 : Nat → AF) (w : Nat → Nat) (h1 : ∀ t, ModP3 (e1 t)) (h2 : ∀ t, ModP3 (e2 t)) (N r : Nat) :
    ModP3 (sT e1 e2 w N r) := ⟨rfl, mp_repc ttF mp_ttF _ _ (mp_cntL e1 e2 w h1 h2 N)⟩

theorem mp_nzL2 (en : Nat → AF) (w : Nat → Nat) (hn : ∀ t, ModP3 (en t)) : ∀ N, ModP3L (nzL2 en w N)
  | 0 => True.intro
  | N + 1 => by
    show ModP3L (match Nat.beq (w N) 0 with | true => nzL2 en w N | false => .cons (en N) (nzL2 en w N))
    cases Nat.beq (w N) 0 with
    | true => exact mp_nzL2 en w hn N
    | false => exact ⟨hn N, mp_nzL2 en w hn N⟩

theorem mp_oF (P : Nat → Bool) (g : Nat → Bool → Nat) (s0 s1 s2 z : AF) (h0 : ModP3 s0) (h1 : ModP3 s1)
    (h2 : ModP3 s2) (hz : ModP3 z) : ModP3 (oF P g s0 s1 s2 z) :=
  ⟨⟨mp_cB _, h0, hz, True.intro⟩, ⟨⟨mp_cB _, h0, hz, True.intro⟩, ⟨⟨mp_cB _, h1, hz, True.intro⟩,
    ⟨⟨mp_cB _, h1, hz, True.intro⟩, ⟨⟨mp_cB _, h2, hz, True.intro⟩, ⟨⟨mp_cB _, h2, hz, True.intro⟩, True.intro⟩⟩⟩⟩⟩⟩

theorem mp_gF2 (P : Nat → Bool) (g : Nat → Bool → Nat) (e1 e2 en : Nat → AF) (w : Nat → Nat) (N : Nat)
    (h1 : ∀ t, ModP3 (e1 t)) (h2 : ∀ t, ModP3 (e2 t)) (hn : ∀ t, ModP3 (en t)) : ModP3 (gF2 P g e1 e2 en w N) :=
  mp_oF P g _ _ _ _ (mp_sT e1 e2 w h1 h2 N 0) (mp_sT e1 e2 w h1 h2 N 1) (mp_sT e1 e2 w h1 h2 N 2) (mp_nzL2 en w hn N)

def MpT (c : Tri) : Prop := (∀ t, ModP3 (c.1 t)) ∧ (∀ t, ModP3 (c.2.1 t)) ∧ (∀ t, ModP3 (c.2.2 t))

/-- **every MOD gate has modulus 3.** -/
theorem mp_tr2 : ∀ (L : List (Lay × Nat)) (c : Tri), MpT c → MpT (tr2 L c)
  | [], _, hc => hc
  | ((R, w, h), _) :: L, c, hc => mp_tr2 L (trL2 R w h c)
      ⟨fun _ => mp_gF2 _ _ _ _ _ _ _ hc.1 hc.2.1 hc.2.2, fun _ => mp_gF2 _ _ _ _ _ _ _ hc.1 hc.2.1 hc.2.2,
        fun _ => mp_gF2 _ _ _ _ _ _ _ hc.1 hc.2.1 hc.2.2⟩

/-! ## AND/OR fan-in -/

theorem fk_ttF (K : Nat) : FanK K ttF := ⟨Nat.zero_le K, True.intro⟩
theorem fk_cB (K : Nat) (b : Bool) : FanK K (cB b) := by cases b <;> exact ⟨Nat.zero_le K, True.intro⟩

theorem fk_repc (K : Nat) (f : AF) (hf : FanK K f) : ∀ k l, FanKL K l → FanKL K (repc f k l)
  | 0, _, hl => hl
  | k + 1, l, hl => ⟨hf, fk_repc K f hf k l hl⟩

theorem fk_cntL (K : Nat) (e1 e2 : Nat → AF) (w : Nat → Nat) (h1 : ∀ t, FanK K (e1 t)) (h2 : ∀ t, FanK K (e2 t)) :
    ∀ N, FanKL K (cntL e1 e2 w N)
  | 0 => True.intro
  | N + 1 => fk_repc K _ (h1 N) _ _ (fk_repc K _ (h2 N) _ _ (fk_cntL K e1 e2 w h1 h2 N))

theorem fk_sT (K : Nat) (e1 e2 : Nat → AF) (w : Nat → Nat) (h1 : ∀ t, FanK K (e1 t)) (h2 : ∀ t, FanK K (e2 t))
    (N r : Nat) : FanK K (sT e1 e2 w N r) := fk_repc K ttF (fk_ttF K) _ _ (fk_cntL K e1 e2 w h1 h2 N)

theorem fk_nzL2 (K : Nat) (en : Nat → AF) (w : Nat → Nat) (hn : ∀ t, FanK K (en t)) :
    ∀ N, FanKL K (nzL2 en w N) ∧ lenL (nzL2 en w N) ≤ N
  | 0 => ⟨True.intro, Nat.le_refl 0⟩
  | N + 1 => by
    show FanKL K (match Nat.beq (w N) 0 with | true => nzL2 en w N | false => .cons (en N) (nzL2 en w N)) ∧
      lenL (match Nat.beq (w N) 0 with | true => nzL2 en w N | false => .cons (en N) (nzL2 en w N)) ≤ N + 1
    have ih := fk_nzL2 K en w hn N
    cases Nat.beq (w N) 0 with
    | true => exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩
    | false => exact ⟨⟨hn N, ih.1⟩, Nat.succ_le_succ ih.2⟩

theorem fk_oF (K : Nat) (hK : 6 ≤ K) (P : Nat → Bool) (g : Nat → Bool → Nat) (s0 s1 s2 z : AF) (h0 : FanK K s0)
    (h1 : FanK K s1) (h2 : FanK K s2) (hz : FanK K z) : FanK K (oF P g s0 s1 s2 z) :=
  have h3 : 3 ≤ K := Nat.le_trans (Nat.le_add_right 3 3) hK
  ⟨hK, ⟨h3, fk_cB K _, h0, hz, True.intro⟩, ⟨h3, fk_cB K _, h0, hz, True.intro⟩, ⟨h3, fk_cB K _, h1, hz, True.intro⟩,
    ⟨h3, fk_cB K _, h1, hz, True.intro⟩, ⟨h3, fk_cB K _, h2, hz, True.intro⟩, ⟨h3, fk_cB K _, h2, hz, True.intro⟩,
    True.intro⟩

theorem fk_gF2 (K : Nat) (hK : 6 ≤ K) (P : Nat → Bool) (g : Nat → Bool → Nat) (e1 e2 en : Nat → AF) (w : Nat → Nat)
    (N : Nat) (hNK : N ≤ K) (h1 : ∀ t, FanK K (e1 t)) (h2 : ∀ t, FanK K (e2 t)) (hn : ∀ t, FanK K (en t)) :
    FanK K (gF2 P g e1 e2 en w N) :=
  fk_oF K hK P g _ _ _ _ (fk_sT K e1 e2 w h1 h2 N 0) (fk_sT K e1 e2 w h1 h2 N 1) (fk_sT K e1 e2 w h1 h2 N 2)
    ⟨Nat.le_trans (fk_nzL2 K en w hn N).2 hNK, (fk_nzL2 K en w hn N).1⟩

def FkT (K : Nat) (c : Tri) : Prop := (∀ t, FanK K (c.1 t)) ∧ (∀ t, FanK K (c.2.1 t)) ∧ (∀ t, FanK K (c.2.2 t))

/-- every layer reads at most K inputs. -/
def RleK (K : Nat) : List (Lay × Nat) → Prop
  | [] => True
  | ((R, _, _), _) :: L => R ≤ K ∧ RleK K L

/-- **every AND/OR gate has fan-in at most K.** -/
theorem fk_tr2 (K : Nat) (hK : 6 ≤ K) : ∀ (L : List (Lay × Nat)) (c : Tri), RleK K L → FkT K c → FkT K (tr2 L c)
  | [], _, _, hc => hc
  | ((R, w, h), _) :: L, c, hR, hc => fk_tr2 K hK L (trL2 R w h c) hR.2
      ⟨fun _ => fk_gF2 K hK _ _ _ _ _ _ _ hR.1 hc.1 hc.2.1 hc.2.2,
        fun _ => fk_gF2 K hK _ _ _ _ _ _ _ hR.1 hc.1 hc.2.1 hc.2.2,
        fun _ => fk_gF2 K hK _ _ _ _ _ _ _ hR.1 hc.1 hc.2.1 hc.2.2⟩

/-! ## Depth -/

theorem dp_cB (b : Bool) : dpA (cB b) ≤ 1 := by cases b <;> exact Nat.le_refl 1

theorem dp_repc (d : Nat) (f : AF) (hf : dpA f ≤ d) : ∀ k l, dpL l ≤ d → dpL (repc f k l) ≤ d
  | 0, _, hl => hl
  | k + 1, l, hl => max_le _ _ _ hf (dp_repc d f hf k l hl)

theorem dp_cntL (d : Nat) (e1 e2 : Nat → AF) (w : Nat → Nat) (h1 : ∀ t, dpA (e1 t) ≤ d) (h2 : ∀ t, dpA (e2 t) ≤ d) :
    ∀ N, dpL (cntL e1 e2 w N) ≤ d
  | 0 => Nat.zero_le d
  | N + 1 => dp_repc d _ (h1 N) _ _ (dp_repc d _ (h2 N) _ _ (dp_cntL d e1 e2 w h1 h2 N))

theorem dp_sT (d : Nat) (hd : 1 ≤ d) (e1 e2 : Nat → AF) (w : Nat → Nat) (h1 : ∀ t, dpA (e1 t) ≤ d)
    (h2 : ∀ t, dpA (e2 t) ≤ d) (N r : Nat) : dpA (sT e1 e2 w N r) ≤ d + 1 :=
  Nat.succ_le_succ (dp_repc d ttF hd _ _ (dp_cntL d e1 e2 w h1 h2 N))

theorem dp_nzL2 (d : Nat) (en : Nat → AF) (w : Nat → Nat) (hn : ∀ t, dpA (en t) ≤ d) : ∀ N, dpL (nzL2 en w N) ≤ d
  | 0 => Nat.zero_le d
  | N + 1 => by
    show dpL (match Nat.beq (w N) 0 with | true => nzL2 en w N | false => .cons (en N) (nzL2 en w N)) ≤ d
    cases Nat.beq (w N) 0 with
    | true => exact dp_nzL2 d en w hn N
    | false => exact max_le _ _ _ (hn N) (dp_nzL2 d en w hn N)

theorem dp_cs3 (d : Nat) (hd : 1 ≤ d) (p : Bool) (s z : AF) (hs : dpA s ≤ d + 1) (hz : dpA z ≤ d + 1) :
    dpA (cs p s z) ≤ d + 2 :=
  Nat.succ_le_succ (max_le _ _ _ (Nat.le_trans (dp_cB p) (Nat.le_succ_of_le hd))
    (max_le _ _ _ hs (max_le _ _ _ hz (Nat.zero_le _))))

theorem dp_oF (d : Nat) (hd : 1 ≤ d) (P : Nat → Bool) (g : Nat → Bool → Nat) (s0 s1 s2 z : AF) (h0 : dpA s0 ≤ d + 1)
    (h1 : dpA s1 ≤ d + 1) (h2 : dpA s2 ≤ d + 1) (hz : dpA z ≤ d + 1) : dpA (oF P g s0 s1 s2 z) ≤ d + 3 :=
  Nat.succ_le_succ (max_le _ _ _ (dp_cs3 d hd _ _ _ h0 hz) (max_le _ _ _ (dp_cs3 d hd _ _ _ h0 hz)
    (max_le _ _ _ (dp_cs3 d hd _ _ _ h1 hz) (max_le _ _ _ (dp_cs3 d hd _ _ _ h1 hz)
    (max_le _ _ _ (dp_cs3 d hd _ _ _ h2 hz) (max_le _ _ _ (dp_cs3 d hd _ _ _ h2 hz) (Nat.zero_le _)))))))

theorem dp_gF2 (d : Nat) (hd : 1 ≤ d) (P : Nat → Bool) (g : Nat → Bool → Nat) (e1 e2 en : Nat → AF)
    (w : Nat → Nat) (N : Nat) (h1 : ∀ t, dpA (e1 t) ≤ d) (h2 : ∀ t, dpA (e2 t) ≤ d) (hn : ∀ t, dpA (en t) ≤ d) :
    dpA (gF2 P g e1 e2 en w N) ≤ d + 3 :=
  dp_oF d hd P g _ _ _ _ (dp_sT d hd e1 e2 w h1 h2 N 0) (dp_sT d hd e1 e2 w h1 h2 N 1) (dp_sT d hd e1 e2 w h1 h2 N 2)
    (Nat.succ_le_succ (dp_nzL2 d en w hn N))

def DpT (d : Nat) (c : Tri) : Prop := (∀ t, dpA (c.1 t) ≤ d) ∧ (∀ t, dpA (c.2.1 t) ≤ d) ∧ (∀ t, dpA (c.2.2 t) ≤ d)

def lenC : List (Lay × Nat) → Nat
  | [] => 0
  | _ :: L => lenC L + 1

/-- **the depth grows by at most 3 per layer.** -/
theorem dp_tr2 : ∀ (L : List (Lay × Nat)) (d : Nat) (c : Tri), 1 ≤ d → DpT d c → DpT (d + 3 * lenC L) (tr2 L c)
  | [], d, _, _, hc => hc
  | ((R, w, h), _) :: L, d, c, hd, hc => by
    have e : d + 3 * (lenC L + 1) = d + 3 + 3 * lenC L := by lib_nat
    show DpT (d + 3 * (lenC L + 1)) (tr2 L (trL2 R w h c))
    rw [e]
    exact dp_tr2 L (d + 3) (trL2 R w h c) (Nat.le_trans hd (Nat.le_add_right d 3))
      ⟨fun _ => dp_gF2 d hd _ _ _ _ _ _ _ hc.1 hc.2.1 hc.2.2, fun _ => dp_gF2 d hd _ _ _ _ _ _ _ hc.1 hc.2.1 hc.2.2,
        fun _ => dp_gF2 d hd _ _ _ _ _ _ _ hc.1 hc.2.1 hc.2.2⟩

end LibAccCircAF2

#print axioms LibAccCircAF2.any_nzL2
#print axioms LibAccCircAF2.zero_test2
#print axioms LibAccCircAF2.gate_af2
#print axioms LibAccCircAF2.trL2_carry
#print axioms LibAccCircAF2.tr2_carry
#print axioms LibAccCircAF2.inpL_carry
#print axioms LibAccCircAF2.circ_af2
#print axioms LibAccCircAF2.mp_ttF
#print axioms LibAccCircAF2.mp_ffF
#print axioms LibAccCircAF2.mp_cB
#print axioms LibAccCircAF2.mp_repc
#print axioms LibAccCircAF2.mp_cntL
#print axioms LibAccCircAF2.mp_sT
#print axioms LibAccCircAF2.mp_nzL2
#print axioms LibAccCircAF2.mp_oF
#print axioms LibAccCircAF2.mp_gF2
#print axioms LibAccCircAF2.mp_tr2
#print axioms LibAccCircAF2.fk_ttF
#print axioms LibAccCircAF2.fk_cB
#print axioms LibAccCircAF2.fk_repc
#print axioms LibAccCircAF2.fk_cntL
#print axioms LibAccCircAF2.fk_sT
#print axioms LibAccCircAF2.fk_nzL2
#print axioms LibAccCircAF2.fk_oF
#print axioms LibAccCircAF2.fk_gF2
#print axioms LibAccCircAF2.fk_tr2
#print axioms LibAccCircAF2.dp_cB
#print axioms LibAccCircAF2.dp_repc
#print axioms LibAccCircAF2.dp_cntL
#print axioms LibAccCircAF2.dp_sT
#print axioms LibAccCircAF2.dp_nzL2
#print axioms LibAccCircAF2.dp_cs3
#print axioms LibAccCircAF2.dp_oF
#print axioms LibAccCircAF2.dp_gF2
#print axioms LibAccCircAF2.dp_tr2
