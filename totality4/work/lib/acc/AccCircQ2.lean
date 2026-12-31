/-
  lib/acc/AccCircQ2.lean — T46 shared library, P vs NP cell 5' (round 1602, route F12 for prime powers): the shape
  of the formulas of AccCircQ, as Smolensky's bound for prime-power moduli (AccTPpSize.smol_lowerPpw) asks for.
    mpQ_trQ   if q = (k+1)^J, every MOD gate has modulus (k+1)^J (ModPpw k J)
    fkQ_trQ   every AND/OR gate has fan-in ≤ K when 2q ≤ K, 3 ≤ K and K bounds every layer's input range
    dpQ_trQ   the depth is at most d + 3 · (number of layers) when the inputs have depth ≤ d, 1 ≤ d.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCircQ
import lib.acc.AccTPp

namespace LibAccCircQ2
open Found.Pnp815 LibAccGateAF LibAccGateQ LibAccCircQ LibAccCircAF2
open LibAccDepGen (Lay)
open LibAccTPp (ModPpw ModPpwL)
open LibAccEwAF3 (FanK FanKL lenL)
open LibAccEwAF4 (max_le)

/-! ## MOD gates of modulus (k+1)^J -/

theorem mpp_cB (k J : Nat) (b : Bool) : ModPpw k J (cB b) := by cases b <;> exact True.intro

theorem mpp_repc (k J : Nat) (f : AF) (hf : ModPpw k J f) : ∀ n l, ModPpwL k J l → ModPpwL k J (repc f n l)
  | 0, _, hl => hl
  | n + 1, l, hl => ⟨hf, mpp_repc k J f hf n l hl⟩

theorem mpp_cq (k J q : Nat) (e : Nat → Nat → AF) (t a : Nat) (he : ∀ j, ModPpw k J (e j t)) :
    ∀ c l, ModPpwL k J l → ModPpwL k J (cq q e t a c l)
  | 0, _, hl => hl
  | c + 1, l, hl => mpp_repc k J _ (he (c + 1)) _ _ (mpp_cq k J q e t a he c l hl)

theorem mpp_cntQ (k J q : Nat) (e : Nat → Nat → AF) (w : Nat → Nat) (he : ∀ j t, ModPpw k J (e j t)) :
    ∀ N, ModPpwL k J (cntQ q e w N)
  | 0 => True.intro
  | N + 1 => mpp_cq k J q e N (w N) (fun j => he j N) _ _ (mpp_cntQ k J q e w he N)

theorem mpp_sTQ (k J : Nat) (e : Nat → Nat → AF) (w : Nat → Nat) (he : ∀ j t, ModPpw k J (e j t)) (N r : Nat) :
    ModPpw k J (sTQ ((k + 1) ^ J) e w N r) :=
  ⟨⟨J, Nat.le_refl J, rfl⟩, mpp_repc k J ttF True.intro _ _ (mpp_cntQ k J _ e w he N)⟩

theorem mpp_nzL2 (k J : Nat) (en : Nat → AF) (w : Nat → Nat) (hn : ∀ t, ModPpw k J (en t)) : ∀ N, ModPpwL k J (nzL2 en w N)
  | 0 => True.intro
  | N + 1 => by
    show ModPpwL k J (match Nat.beq (w N) 0 with | true => nzL2 en w N | false => .cons (en N) (nzL2 en w N))
    cases Nat.beq (w N) 0 with
    | true => exact mpp_nzL2 k J en w hn N
    | false => exact ⟨hn N, mpp_nzL2 k J en w hn N⟩

theorem mpp_osL (k J : Nat) (P : Nat → Bool) (g : Nat → Bool → Nat) (s : Nat → AF) (z : AF) (hs : ∀ r, ModPpw k J (s r))
    (hz : ModPpw k J z) : ∀ R, ModPpwL k J (osL P g s z R)
  | 0 => True.intro
  | R + 1 => ⟨⟨mpp_cB k J _, hs R, hz, True.intro⟩, ⟨mpp_cB k J _, hs R, hz, True.intro⟩, mpp_osL k J P g s z hs hz R⟩

theorem mpp_gFQ (k J : Nat) (P : Nat → Bool) (g : Nat → Bool → Nat) (e : Nat → Nat → AF) (en : Nat → AF)
    (w : Nat → Nat) (N : Nat) (he : ∀ j t, ModPpw k J (e j t)) (hn : ∀ t, ModPpw k J (en t)) :
    ModPpw k J (gFQ ((k + 1) ^ J) P g e en w N) :=
  mpp_osL k J P g (fun r => sTQ ((k + 1) ^ J) e w N r) (zT2 en w N) (fun r => mpp_sTQ k J e w he N r)
    (show ModPpwL k J (nzL2 en w N) from mpp_nzL2 k J en w hn N) _

def MpQ (k J : Nat) (c : Car) : Prop := (∀ j t, ModPpw k J (c.1 j t)) ∧ ∀ t, ModPpw k J (c.2 t)

/-- **every MOD gate has modulus (k+1)^J.** -/
theorem mpQ_trQ (k J : Nat) : ∀ (L : List (Lay × Nat)) (c : Car), MpQ k J c → MpQ k J (trQ ((k + 1) ^ J) L c)
  | [], _, hc => hc
  | ((R, w, h), _) :: L, c, hc => mpQ_trQ k J L (trLQ ((k + 1) ^ J) R w h c)
      ⟨fun _ _ => mpp_gFQ k J _ _ _ _ _ _ hc.1 hc.2, fun _ => mpp_gFQ k J _ _ _ _ _ _ hc.1 hc.2⟩

/-! ## AND/OR fan-in -/

theorem fk_repcQ (K : Nat) (f : AF) (hf : FanK K f) : ∀ n l, FanKL K l → FanKL K (repc f n l)
  | 0, _, hl => hl
  | n + 1, l, hl => ⟨hf, fk_repcQ K f hf n l hl⟩

theorem fk_cq (K q : Nat) (e : Nat → Nat → AF) (t a : Nat) (he : ∀ j, FanK K (e j t)) :
    ∀ c l, FanKL K l → FanKL K (cq q e t a c l)
  | 0, _, hl => hl
  | c + 1, l, hl => fk_repcQ K _ (he (c + 1)) _ _ (fk_cq K q e t a he c l hl)

theorem fk_cntQ (K q : Nat) (e : Nat → Nat → AF) (w : Nat → Nat) (he : ∀ j t, FanK K (e j t)) :
    ∀ N, FanKL K (cntQ q e w N)
  | 0 => True.intro
  | N + 1 => fk_cq K q e N (w N) (fun j => he j N) _ _ (fk_cntQ K q e w he N)

theorem fk_sTQ (K q : Nat) (e : Nat → Nat → AF) (w : Nat → Nat) (he : ∀ j t, FanK K (e j t)) (N r : Nat) :
    FanK K (sTQ q e w N r) := fk_repcQ K ttF ⟨Nat.zero_le K, True.intro⟩ _ _ (fk_cntQ K q e w he N)

theorem fk_osL (K : Nat) (hK : 3 ≤ K) (P : Nat → Bool) (g : Nat → Bool → Nat) (s : Nat → AF) (z : AF)
    (hs : ∀ r, FanK K (s r)) (hz : FanK K z) : ∀ R, FanKL K (osL P g s z R) ∧ lenL (osL P g s z R) = R + R
  | 0 => ⟨True.intro, rfl⟩
  | R + 1 => by
    have ih := fk_osL K hK P g s z hs hz R
    have hcB : ∀ b : Bool, FanK K (cB b) := fun b => by cases b <;> exact ⟨Nat.zero_le K, True.intro⟩
    refine ⟨⟨⟨hK, hcB _, hs R, hz, True.intro⟩, ⟨hK, hcB _, hs R, hz, True.intro⟩, ih.1⟩, ?_⟩
    show lenL (osL P g s z R) + 1 + 1 = R + 1 + (R + 1)
    rw [ih.2]; lib_nat

theorem fk_gFQ (K q : Nat) (hK3 : 3 ≤ K) (hKq : q + q ≤ K) (P : Nat → Bool) (g : Nat → Bool → Nat)
    (e : Nat → Nat → AF) (en : Nat → AF) (w : Nat → Nat) (N : Nat) (hNK : N ≤ K) (he : ∀ j t, FanK K (e j t))
    (hn : ∀ t, FanK K (en t)) : FanK K (gFQ q P g e en w N) := by
  have hz : FanK K (zT2 en w N) := ⟨Nat.le_trans (fk_nzL2 K en w hn N).2 hNK, (fk_nzL2 K en w hn N).1⟩
  have h := fk_osL K hK3 P g _ _ (fun r => fk_sTQ K q e w he N r) hz q
  exact ⟨by rw [h.2]; exact hKq, h.1⟩

def FkQ (K : Nat) (c : Car) : Prop := (∀ j t, FanK K (c.1 j t)) ∧ ∀ t, FanK K (c.2 t)

/-- **every AND/OR gate has fan-in at most K.** -/
theorem fkQ_trQ (K q : Nat) (hK3 : 3 ≤ K) (hKq : q + q ≤ K) : ∀ (L : List (Lay × Nat)) (c : Car), RleK K L → FkQ K c →
    FkQ K (trQ q L c)
  | [], _, _, hc => hc
  | ((R, w, h), _) :: L, c, hR, hc => fkQ_trQ K q hK3 hKq L (trLQ q R w h c) hR.2
      ⟨fun _ _ => fk_gFQ K q hK3 hKq _ _ _ _ _ _ hR.1 hc.1 hc.2, fun _ => fk_gFQ K q hK3 hKq _ _ _ _ _ _ hR.1 hc.1 hc.2⟩

/-! ## Depth -/

theorem dp_cq (d q : Nat) (e : Nat → Nat → AF) (t a : Nat) (he : ∀ j, dpA (e j t) ≤ d) :
    ∀ c l, dpL l ≤ d → dpL (cq q e t a c l) ≤ d
  | 0, _, hl => hl
  | c + 1, l, hl => dp_repc d _ (he (c + 1)) _ _ (dp_cq d q e t a he c l hl)

theorem dp_cntQ (d q : Nat) (e : Nat → Nat → AF) (w : Nat → Nat) (he : ∀ j t, dpA (e j t) ≤ d) :
    ∀ N, dpL (cntQ q e w N) ≤ d
  | 0 => Nat.zero_le d
  | N + 1 => dp_cq d q e N (w N) (fun j => he j N) _ _ (dp_cntQ d q e w he N)

theorem dp_osL (d : Nat) (hd : 1 ≤ d) (P : Nat → Bool) (g : Nat → Bool → Nat) (s : Nat → AF) (z : AF)
    (hs : ∀ r, dpA (s r) ≤ d + 1) (hz : dpA z ≤ d + 1) : ∀ R, dpL (osL P g s z R) ≤ d + 2
  | 0 => Nat.zero_le _
  | R + 1 => max_le _ _ _ (dp_cs3 d hd _ _ _ (hs R) hz)
      (max_le _ _ _ (dp_cs3 d hd _ _ _ (hs R) hz) (dp_osL d hd P g s z hs hz R))

theorem dp_gFQ (d q : Nat) (hd : 1 ≤ d) (P : Nat → Bool) (g : Nat → Bool → Nat) (e : Nat → Nat → AF) (en : Nat → AF)
    (w : Nat → Nat) (N : Nat) (he : ∀ j t, dpA (e j t) ≤ d) (hn : ∀ t, dpA (en t) ≤ d) :
    dpA (gFQ q P g e en w N) ≤ d + 3 :=
  Nat.succ_le_succ (dp_osL d hd P g (fun r => sTQ q e w N r) (zT2 en w N)
    (fun r => show dpL (repc ttF ((q - 1) * r) (cntQ q e w N)) + 1 ≤ d + 1 from
      Nat.succ_le_succ (dp_repc d ttF hd _ _ (dp_cntQ d q e w he N)))
    (show dpL (nzL2 en w N) + 1 ≤ d + 1 from Nat.succ_le_succ (dp_nzL2 d en w hn N)) q)

def DpQ (d : Nat) (c : Car) : Prop := (∀ j t, dpA (c.1 j t) ≤ d) ∧ ∀ t, dpA (c.2 t) ≤ d

/-- **the depth grows by at most 3 per layer.** -/
theorem dpQ_trQ (q : Nat) : ∀ (L : List (Lay × Nat)) (d : Nat) (c : Car), 1 ≤ d → DpQ d c →
    DpQ (d + 3 * lenC L) (trQ q L c)
  | [], d, _, _, hc => hc
  | ((R, w, h), _) :: L, d, c, hd, hc => by
    have e : d + 3 * (lenC L + 1) = d + 3 + 3 * lenC L := by lib_nat
    show DpQ (d + 3 * (lenC L + 1)) (trQ q L (trLQ q R w h c))
    rw [e]
    exact dpQ_trQ q L (d + 3) (trLQ q R w h c) (Nat.le_trans hd (Nat.le_add_right d 3))
      ⟨fun _ _ => dp_gFQ d q hd _ _ _ _ _ _ hc.1 hc.2, fun _ => dp_gFQ d q hd _ _ _ _ _ _ hc.1 hc.2⟩

end LibAccCircQ2

#print axioms LibAccCircQ2.mpp_cB
#print axioms LibAccCircQ2.mpp_repc
#print axioms LibAccCircQ2.mpp_cq
#print axioms LibAccCircQ2.mpp_cntQ
#print axioms LibAccCircQ2.mpp_sTQ
#print axioms LibAccCircQ2.mpp_nzL2
#print axioms LibAccCircQ2.mpp_osL
#print axioms LibAccCircQ2.mpp_gFQ
#print axioms LibAccCircQ2.mpQ_trQ
#print axioms LibAccCircQ2.fk_repcQ
#print axioms LibAccCircQ2.fk_cq
#print axioms LibAccCircQ2.fk_cntQ
#print axioms LibAccCircQ2.fk_sTQ
#print axioms LibAccCircQ2.fk_osL
#print axioms LibAccCircQ2.fk_gFQ
#print axioms LibAccCircQ2.fkQ_trQ
#print axioms LibAccCircQ2.dp_cq
#print axioms LibAccCircQ2.dp_cntQ
#print axioms LibAccCircQ2.dp_osL
#print axioms LibAccCircQ2.dp_gFQ
#print axioms LibAccCircQ2.dpQ_trQ
