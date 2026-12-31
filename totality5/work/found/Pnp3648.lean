/-
  T330 piece 3648. found/Pnp3648 -- chain 3, step c5d-15b: the per-layer conditions of the bound-list value bound for
  the formula's layer list.
  Every layer of window 4's layer list glOf S R ps kd n t L has width n, threshold field t and modulus index
  kAt R ps kd l, which is at most K when kd and every listed index are (kAt_le); so every entry y of its code list has
  y.2.2.1 = n, y.2.2.2 = t and y.2.1 <= K (lay_glOf). LayOK M E n t k collects the ten numeric conditions that
  vb_bdOfT (Pnp3509) asks of each layer; if it holds for every k <= K, it holds at every entry of the layer list term glT
  (lay_glT via den_glT of Pnp3342), and so the bound-list term bdOfT (glT ...) E has value bound V (vb_bdOf_glT).
    * LayOK, lay_glOf, suf_mem1, hx_of, lay_glT, vb_bdOf_glT.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3545
import found.Pnp3509

namespace Found.Pnp3648
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3306 (glTy encGL)
open Found.Pnp3307 (bdOfT)
open Found.Pnp3479 (Suf mem_suf)

/-- the ten numeric conditions of vb_bdOfT at one layer (width n, threshold t, modulus index k). -/
def LayOK (M E n t k : Nat) : Prop :=
  Nat.le (Nat.mul 8 n) M /\ Nat.le (Nat.mul (Nat.mul 8 n) (Nat.succ k)) M /\
  Nat.le t M /\ Nat.le (Nat.mul t k) M /\ Nat.le (Nat.succ k) M /\
  (forall i, Nat.le i E -> Nat.le (LibAccLucasB.pp (Nat.succ k) i) M) /\
  (forall i, Nat.le i E -> Nat.le (LibAccGateDeg.dE k i) M) /\
  (forall j, Nat.le j (LibAccLayerDeg.Eb k t E) -> Nat.le (Nat.pow (Nat.mul (Nat.mul 8 n) (Nat.succ k)) j) M) /\
  Nat.le (LibAccLayerDeg.Eb k t E) M /\
  Nat.le (LibAccLayerNormP.BP n k t E) M

/-- **every entry of the layer list has the given width and threshold and a modulus index at most K.** -/
theorem lay_glOf (S : List LibAccTimedSlots.Slot) (R : Nat) (ps : List Nat) (kd n t K : Nat) (hkd : kd <= K)
    (hps : forall i, i < R -> LibAccPrimeList.nthD ps i <= K) :
    forall (L : Nat) (y : Ty.D glTy), List.Mem y ((LibAccToLCGL.glOf S R ps kd n t L).map encGL) ->
      y.2.2.1 = n /\ y.2.2.2 = t /\ Nat.le y.2.1 K
  | 0, _, h => nomatch h
  | L + 1, _, .head _ => ⟨rfl, rfl, LibAccMixedBX.kAt_le R ps kd K hkd hps (L + 1)⟩
  | L + 1, y, .tail _ h => lay_glOf S R ps kd n t K hkd hps L y h

theorem suf_mem1 {A : Type} (x : A) (tl L : List A) (h : Suf (x :: tl) L) : List.Mem x L :=
  match h with
  | ⟨v, e⟩ => e ▸ mem_suf x tl v

/-- **the per-layer conditions of vb_bdOfT from LayOK at every entry.** -/
theorem hx_of (M E : Nat) (Gl : List (Ty.D glTy)) (h : forall y, List.Mem y Gl -> LayOK M E y.2.2.1 y.2.2.2 y.2.1) :
    forall (x : Ty.D glTy) (tl : List (Ty.D glTy)), Suf (x :: tl) Gl ->
      Nat.le (Nat.mul 8 x.2.2.1) M /\ Nat.le (Nat.mul (Nat.mul 8 x.2.2.1) (Nat.succ x.2.1)) M /\
      Nat.le x.2.2.2 M /\ Nat.le (Nat.mul x.2.2.2 x.2.1) M /\ Nat.le (Nat.succ x.2.1) M /\
      (forall i, Nat.le i E -> Nat.le (LibAccLucasB.pp (Nat.succ x.2.1) i) M) /\
      (forall i, Nat.le i E -> Nat.le (LibAccGateDeg.dE x.2.1 i) M) /\
      (forall j, Nat.le j (LibAccLayerDeg.Eb x.2.1 x.2.2.2 E) ->
        Nat.le (Nat.pow (Nat.mul (Nat.mul 8 x.2.2.1) (Nat.succ x.2.1)) j) M) /\
      Nat.le (LibAccLayerDeg.Eb x.2.1 x.2.2.2 E) M /\
      Nat.le (LibAccLayerNormP.BP x.2.2.1 x.2.1 x.2.2.2 E) M :=
  fun x tl hs => h x (suf_mem1 x tl Gl hs)

variable {G : List Ty}

/-- **LayOK at every entry of the layer list term, from LayOK at every modulus index up to K.** -/
theorem lay_glT (n R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (Mf : Nat)
    (kd B Lm : Tm G .nat) (bits : Tm G (.list .bool)) (r : Env G) (f : Found.Pnp815.AF)
    (hb : den bits r = Found.Pnp821.encA f []) (hm : LibAccPrimeList.ModsOK (fun m => m <= Mf) f) (K M E : Nat)
    (hkd : Nat.le (den kd r) K) (hps : forall i : Nat, Nat.lt i (den R r) -> LibAccPrimeList.nthD (den psL r) i <= K)
    (hall : forall k, k <= K -> LayOK M E (den B r)
      (LibAccSymClosedMD.tF (den n r) (den R r) (den psL r) fac f (den Lm r)) k) :
    forall y, List.Mem y (den (Found.Pnp3342.glT n R psL fac Mf kd B Lm bits) r) -> LayOK M E y.2.2.1 y.2.2.2 y.2.1 := by
  rw [Found.Pnp3342.den_glT n R psL fac Mf kd B Lm bits r f hb hm]
  intro y hy
  have h := lay_glOf _ (den R r) (den psL r) (den kd r) (den B r) _ K hkd hps _ y hy
  rw [h.1, h.2.1]
  exact hall y.2.1 h.2.2

/-- **the bound-list term of the formula's layer list has value bound V.** -/
theorem vb_bdOf_glT (n R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (Mf : Nat)
    (kd B Lm : Tm G .nat) (bits : Tm G (.list .bool)) (r : Env G) (f : Found.Pnp815.AF)
    (hb : den bits r = Found.Pnp821.encA f []) (hm : LibAccPrimeList.ModsOK (fun m => m <= Mf) f)
    (K M V : Nat) (E : Tm G .nat)
    (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 6 * 8 + 2 <= V) (h8M : 8 <= M)
    (hG : VB V (Found.Pnp3342.glT n R psL fac Mf kd B Lm bits) r) (hE : VB V E r) (hEM : Nat.le (den E r) M)
    (hout : (cV (vc (.list (.prod .nat .nat)) (den (bdOfT (Found.Pnp3342.glT n R psL fac Mf kd B Lm bits) E) r))).length <= V)
    (hkd : Nat.le (den kd r) K) (hps : forall i : Nat, Nat.lt i (den R r) -> LibAccPrimeList.nthD (den psL r) i <= K)
    (hall : forall k, k <= K -> LayOK M (den E r) (den B r)
      (LibAccSymClosedMD.tF (den n r) (den R r) (den psL r) fac f (den Lm r)) k) :
    VB V (bdOfT (Found.Pnp3342.glT n R psL fac Mf kd B Lm bits) E) r :=
  Found.Pnp3509.vb_bdOfT M V h3 h8 h8M _ E r hG hE hEM hout
    (hx_of M (den E r) _ (lay_glT n R psL fac Mf kd B Lm bits r f hb hm K M (den E r) hkd hps hall))

end Found.Pnp3648

#print axioms Found.Pnp3648.lay_glOf
#print axioms Found.Pnp3648.suf_mem1
#print axioms Found.Pnp3648.hx_of
#print axioms Found.Pnp3648.lay_glT
#print axioms Found.Pnp3648.vb_bdOf_glT
