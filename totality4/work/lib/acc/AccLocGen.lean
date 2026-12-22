/-
  lib/acc/AccLocGen.lean — T46 shared library, P vs NP cell 5' (round 47a, wall W5 in general form): local formulas
  with one oracle per gate. A gate is a pair (S, Q): it reads the variables S (|S| ≤ ℓ) and applies its own Boolean
  function Q; the formula is the AND of its gates. For any split, the subfunction on the block is fixed by
  (the outside values of every gate touching the block, ℓ bits each) and (the AND of the other gates, one bit)
  (key_det), so pairwise different subfunctions number at most 2^(ℓ·t_B + 1) (gen_block); summed over the blocks
  inBi r i (i < m) the exponents are ≤ ℓ·(ℓ·t) + m (gen_sum). Because each gate has its own Q, constants and negated
  literals substituted by a projection stay inside the model (the step AccMagLocal's shared oracle could not take).
  ED on K + 1 blocks then needs w·K·(K + 1) ≤ ℓ·(ℓ·t) + K + 1 (ed_no_local_gen).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEdNoLocal

namespace LibAccLocGen
open LibAccNechSep LibAccNechED LibAccW5Sum

abbrev Gate := List Nat × (List Bool → Bool)

def vmap (z : Nat → Bool) : List Nat → List Bool
  | [] => []
  | i :: S => z i :: vmap z S

/-- value of the AND of the gates. -/
def evGs (x : Nat → Bool) : List Gate → Bool
  | [] => true
  | g :: Gs => g.2 (vmap x g.1) && evGs x Gs

def touch (inB : Nat → Bool) : List Nat → Bool
  | [] => false
  | i :: S => inB i || touch inB S

/-- the first ℓ values (padded). -/
def takeP (z : Nat → Bool) : Nat → List Nat → List Bool
  | 0, _ => []
  | ℓ + 1, [] => false :: takeP z ℓ []
  | ℓ + 1, i :: S => z i :: takeP z ℓ S

theorem len_takeP (z : Nat → Bool) : ∀ ℓ S, (takeP z ℓ S).length = ℓ
  | 0, _ => rfl
  | ℓ + 1, [] => congrArg (· + 1) (len_takeP z ℓ [])
  | ℓ + 1, _ :: S => congrArg (· + 1) (len_takeP z ℓ S)

theorem takeP_eq (z1 z2 : Nat → Bool) : ∀ ℓ S, S.length ≤ ℓ → takeP z1 ℓ S = takeP z2 ℓ S → vmap z1 S = vmap z2 S
  | _, [], _, _ => rfl
  | 0, _ :: _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | ℓ + 1, i :: S, h, e => by
    have e' := List.cons.inj e
    show z1 i :: vmap z1 S = z2 i :: vmap z2 S
    rw [e'.1, takeP_eq z1 z2 ℓ S (Nat.le_of_succ_le_succ h) e'.2]

def nT (inB : Nat → Bool) : List Gate → Nat
  | [] => 0
  | g :: Gs => cond (touch inB g.1) 1 0 + nT inB Gs

def keyT (inB : Nat → Bool) (ℓ : Nat) (z : Nat → Bool) : List Gate → List Bool
  | [] => []
  | g :: Gs => cond (touch inB g.1) (takeP z ℓ g.1 ++ keyT inB ℓ z Gs) (keyT inB ℓ z Gs)

def bitN (inB : Nat → Bool) (z : Nat → Bool) : List Gate → Bool
  | [] => true
  | g :: Gs => cond (touch inB g.1) (bitN inB z Gs) (g.2 (vmap z g.1) && bitN inB z Gs)

/-- the touching part at mix y z. -/
def tPart (inB : Nat → Bool) (x : Nat → Bool) : List Gate → Bool
  | [] => true
  | g :: Gs => cond (touch inB g.1) (g.2 (vmap x g.1) && tPart inB x Gs) (tPart inB x Gs)

theorem len_app {X : Type} : ∀ a b : List X, (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app a b]; generalize a.length = x; generalize b.length = y; lib_nat

theorem len_keyT (inB : Nat → Bool) (ℓ : Nat) (z : Nat → Bool) : ∀ Gs, (keyT inB ℓ z Gs).length = ℓ * nT inB Gs
  | [] => (Nat.mul_zero ℓ).symm
  | g :: Gs => by
    show (cond (touch inB g.1) (takeP z ℓ g.1 ++ keyT inB ℓ z Gs) (keyT inB ℓ z Gs)).length =
      ℓ * (cond (touch inB g.1) 1 0 + nT inB Gs)
    cases touch inB g.1 with
    | true =>
      show (takeP z ℓ g.1 ++ keyT inB ℓ z Gs).length = ℓ * (1 + nT inB Gs)
      rw [len_app, len_takeP, len_keyT inB ℓ z Gs, Nat.left_distrib, Nat.mul_one]
    | false =>
      show (keyT inB ℓ z Gs).length = ℓ * (0 + nT inB Gs)
      rw [Nat.zero_add, len_keyT inB ℓ z Gs]

theorem app_cancel {X : Type} : ∀ a b c d : List X, a.length = b.length → a ++ c = b ++ d → a = b ∧ c = d
  | [], [], _, _, _, e => ⟨rfl, e⟩
  | [], _ :: _, _, _, h, _ => absurd h (Nat.noConfusion ·)
  | _ :: _, [], _, _, h, _ => absurd h (Nat.noConfusion ·)
  | x :: a, y :: b, c, d, h, e => by
    have e' := List.cons.inj e
    have r := app_cancel a b c d (Nat.succ.inj h) e'.2
    rw [e'.1, r.1]; exact ⟨rfl, r.2⟩

def mixL (inB : Nat → Bool) (y z : Nat → Bool) : Nat → Bool := LibAccNechAF.mix inB y z

theorem vmap_mix (inB : Nat → Bool) (y z1 z2 : Nat → Bool) : ∀ S, vmap z1 S = vmap z2 S →
    vmap (mixL inB y z1) S = vmap (mixL inB y z2) S
  | [], _ => rfl
  | i :: S, e => by
    have e' := List.cons.inj e
    show LibAccNechAF.mix inB y z1 i :: vmap (mixL inB y z1) S = LibAccNechAF.mix inB y z2 i :: vmap (mixL inB y z2) S
    rw [vmap_mix inB y z1 z2 S e'.2]
    unfold LibAccNechAF.mix; rw [e'.1]

theorem vmap_out (inB : Nat → Bool) (y z : Nat → Bool) : ∀ S, touch inB S = false → vmap (mixL inB y z) S = vmap z S
  | [], _ => rfl
  | i :: S, h => by
    have hi : inB i = false := by
      cases e : inB i with
      | false => rfl
      | true => rw [show touch inB (i :: S) = (inB i || touch inB S) from rfl, e] at h; exact Bool.noConfusion h
    have hS : touch inB S = false := by
      rw [show touch inB (i :: S) = (inB i || touch inB S) from rfl, hi] at h; exact h
    show LibAccNechAF.mix inB y z i :: vmap (mixL inB y z) S = z i :: vmap z S
    rw [vmap_out inB y z S hS]; unfold LibAccNechAF.mix; rw [hi]; rfl

theorem ev_split (inB : Nat → Bool) (y z : Nat → Bool) : ∀ Gs,
    evGs (mixL inB y z) Gs = (tPart inB (mixL inB y z) Gs && bitN inB z Gs)
  | [] => rfl
  | g :: Gs => by
    show (g.2 (vmap (mixL inB y z) g.1) && evGs (mixL inB y z) Gs) =
      (cond (touch inB g.1) (g.2 (vmap (mixL inB y z) g.1) && tPart inB (mixL inB y z) Gs) (tPart inB (mixL inB y z) Gs) &&
       cond (touch inB g.1) (bitN inB z Gs) (g.2 (vmap z g.1) && bitN inB z Gs))
    rw [ev_split inB y z Gs]
    cases e : touch inB g.1 with
    | true =>
      show (g.2 (vmap (mixL inB y z) g.1) && (tPart inB (mixL inB y z) Gs && bitN inB z Gs)) =
        ((g.2 (vmap (mixL inB y z) g.1) && tPart inB (mixL inB y z) Gs) && bitN inB z Gs)
      cases g.2 (vmap (mixL inB y z) g.1) <;> rfl
    | false =>
      rw [vmap_out inB y z g.1 e]
      show (g.2 (vmap z g.1) && (tPart inB (mixL inB y z) Gs && bitN inB z Gs)) =
        (tPart inB (mixL inB y z) Gs && (g.2 (vmap z g.1) && bitN inB z Gs))
      cases g.2 (vmap z g.1) <;> cases tPart inB (mixL inB y z) Gs <;> rfl

/-- all gates read at most ℓ variables. -/
def FanLe (ℓ : Nat) : List Gate → Prop
  | [] => True
  | g :: Gs => g.1.length ≤ ℓ ∧ FanLe ℓ Gs

theorem tpart_det (inB : Nat → Bool) (ℓ : Nat) (y z1 z2 : Nat → Bool) : ∀ Gs, FanLe ℓ Gs →
    keyT inB ℓ z1 Gs = keyT inB ℓ z2 Gs → tPart inB (mixL inB y z1) Gs = tPart inB (mixL inB y z2) Gs
  | [], _, _ => rfl
  | g :: Gs, hf, e => by
    show cond (touch inB g.1) (g.2 (vmap (mixL inB y z1) g.1) && tPart inB (mixL inB y z1) Gs) (tPart inB (mixL inB y z1) Gs) =
      cond (touch inB g.1) (g.2 (vmap (mixL inB y z2) g.1) && tPart inB (mixL inB y z2) Gs) (tPart inB (mixL inB y z2) Gs)
    have e0 : cond (touch inB g.1) (takeP z1 ℓ g.1 ++ keyT inB ℓ z1 Gs) (keyT inB ℓ z1 Gs) =
        cond (touch inB g.1) (takeP z2 ℓ g.1 ++ keyT inB ℓ z2 Gs) (keyT inB ℓ z2 Gs) := e
    cases ht : touch inB g.1 with
    | true =>
      rw [ht] at e0
      have c := app_cancel _ _ _ _ ((len_takeP z1 ℓ g.1).trans (len_takeP z2 ℓ g.1).symm) e0
      rw [vmap_mix inB y z1 z2 g.1 (takeP_eq z1 z2 ℓ g.1 hf.1 c.1), tpart_det inB ℓ y z1 z2 Gs hf.2 c.2]
    | false =>
      rw [ht] at e0
      exact tpart_det inB ℓ y z1 z2 Gs hf.2 e0

/-- **The block subfunction is fixed by the key.** -/
theorem key_det (inB : Nat → Bool) (ℓ : Nat) (Gs : List Gate) (hf : FanLe ℓ Gs) (y z1 z2 : Nat → Bool)
    (e : bitN inB z1 Gs :: keyT inB ℓ z1 Gs = bitN inB z2 Gs :: keyT inB ℓ z2 Gs) :
    evGs (mixL inB y z1) Gs = evGs (mixL inB y z2) Gs := by
  have e' := List.cons.inj e
  rw [ev_split, ev_split, tpart_det inB ℓ y z1 z2 Gs hf e'.2, e'.1]

/-- **Per block.** -/
theorem gen_block (inB : Nat → Bool) (ℓ : Nat) (Gs : List Gate) (hf : FanLe ℓ Gs) (F : (Nat → Bool) → Bool)
    (hF : ∀ x, evGs x Gs = F x) (Zs : List (Nat → Bool)) (hp : PW (LibAccW5.SubO inB F) Zs) :
    Zs.length ≤ 2 ^ (ℓ * nT inB Gs + 1) :=
  LibAccNechCeil.key_pigeon (LibAccW5.SubO inB F) (fun z => bitN inB z Gs :: keyT inB ℓ z Gs) (ℓ * nT inB Gs + 1)
    (fun z => congrArg (· + 1) (len_keyT inB ℓ z Gs))
    (fun a b ⟨y, hy⟩ e => hy (by
      have := key_det inB ℓ Gs hf y a b e
      rw [← hF, ← hF]; exact this)) Zs hp

/-- one gate touches at most |S| blocks. -/
theorem touch_blocks (r m : Nat) : ∀ S : List Nat, sI (fun i => ind (touch (inBi r i) S)) m ≤ S.length
  | [] => Nat.le_of_eq (sI_zero m)
  | v :: S => by
    have h1 : ∀ i, ind (touch (inBi r i) (v :: S)) ≤ ind (Nat.beq (LibMod.dv r v) i) + ind (touch (inBi r i) S) :=
      fun i => ind_or _ _
    refine Nat.le_trans (sI_mono _ _ h1 m) ?_
    rw [sI_add]
    show _ ≤ S.length + 1
    rw [Nat.add_comm S.length]
    exact Nat.add_le_add (one_blk (LibMod.dv r v) m).1 (touch_blocks r m S)

theorem nT_cons (inB : Nat → Bool) (g : Gate) (Gs : List Gate) : nT inB (g :: Gs) = ind (touch inB g.1) + nT inB Gs := rfl

theorem nT_sum (r ℓ m : Nat) : ∀ Gs : List Gate, FanLe ℓ Gs → sI (fun i => nT (inBi r i) Gs) m ≤ ℓ * Gs.length
  | [], _ => by show sI (fun _ => 0) m ≤ ℓ * 0; rw [LibAccW5Sum.sI_zero]; exact Nat.zero_le _
  | g :: Gs, hf => by
    rw [sI_congr _ _ (fun i => nT_cons (inBi r i) g Gs) m, sI_add]
    show _ ≤ ℓ * (Gs.length + 1)
    rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm (ℓ * Gs.length)]
    exact Nat.add_le_add (Nat.le_trans (touch_blocks r m g.1) hf.1) (nT_sum r ℓ m Gs hf.2)

/-- **Summed over the blocks.** -/
theorem gen_sum (r ℓ m : Nat) (Gs : List Gate) (hf : FanLe ℓ Gs) :
    sI (fun i => ℓ * nT (inBi r i) Gs + 1) m ≤ ℓ * (ℓ * Gs.length) + m := by
  rw [sI_add, sI_mul, sI_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (nT_sum r ℓ m Gs hf)) m

/-- **Separated families on every block bound the formula.** -/
theorem sep_sum (r m a ℓ : Nat) (Gs : List Gate) (hf : FanLe ℓ Gs) (F : (Nat → Bool) → Bool)
    (hF : ∀ x, evGs x Gs = F x) (Zs : Nat → List (Nat → Bool))
    (hp : ∀ i, i < m → PW (LibAccW5.SubO (inBi r i) F) (Zs i)) (hl : ∀ i, i < m → (Zs i).length = 2 ^ a) :
    a * m ≤ ℓ * (ℓ * Gs.length) + m := by
  have hle : ∀ i, i < m → a ≤ ℓ * nT (inBi r i) Gs + 1 := fun i hi =>
    LibAccEdNoLocal.pow2_le (by rw [← hl i hi]; exact gen_block (inBi r i) ℓ Gs hf F hF _ (hp i hi))
  have hsum : ∀ k, k ≤ m → sI (fun _ => a) k ≤ sI (fun i => ℓ * nT (inBi r i) Gs + 1) k := fun k => by
    induction k with
    | zero => intro _; exact Nat.le_refl 0
    | succ k ih => intro hk; exact Nat.add_le_add (ih (Nat.le_of_succ_le hk)) (hle k hk)
  have hc : sI (fun _ => a) m = a * m := by
    have := sI_mul a (fun _ => 1) m
    rw [sI_one] at this
    exact (sI_congr _ _ (fun _ => (Nat.mul_one _).symm) m).trans this
  exact Nat.le_trans (Nat.le_of_eq hc.symm) (Nat.le_trans (hsum m (Nat.le_refl _)) (gen_sum r ℓ m Gs hf))

/-- **ED has no local formula with per-gate oracles of small fan-in.** -/
theorem ed_no_local_gen (K w u ℓ : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (Gs : List Gate) (hf : FanLe ℓ Gs)
    (hF : ∀ x, evGs x Gs = edB K (w + u) x) :
    w * K * (K + 1) ≤ ℓ * (ℓ * Gs.length) + (K + 1) :=
  sep_sum (w + u) (K + 1) (w * K) ℓ Gs hf (edB K (w + u)) hF (fun i => LibAccEdNoLocal.famE w u i K)
    (fun i hi => LibAccEdNoLocal.pw_famE K w u i hw hu hi) (fun i _ => LibAccEdNoLocal.len_famE w u i K)

theorem not_inj' : ∀ p q : Bool, (!p) = (!q) → p = q
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => absurd h (by decide)
  | true, false, h => absurd h (by decide)

/-- the same families separate the complement. -/
theorem pw_neg (inB : Nat → Bool) (F : (Nat → Bool) → Bool) (Zs : List (Nat → Bool))
    (h : PW (LibAccW5.SubO inB F) Zs) : PW (LibAccW5.SubO inB (fun x => !F x)) Zs :=
  pw_imp _ _ Zs (fun a b _ _ ⟨y, hy⟩ => ⟨y, fun e => hy (by
    have q : F (LibAccNechAF.mix inB y a) = F (LibAccNechAF.mix inB y b) := not_inj' _ _ e
    exact q)⟩) h

/-- **co-ED has no local formula of small fan-in either.** -/
theorem coed_no_local_gen (K w u ℓ : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (Gs : List Gate) (hf : FanLe ℓ Gs)
    (hF : ∀ x, evGs x Gs = !edB K (w + u) x) :
    w * K * (K + 1) ≤ ℓ * (ℓ * Gs.length) + (K + 1) :=
  sep_sum (w + u) (K + 1) (w * K) ℓ Gs hf (fun x => !edB K (w + u) x) hF (fun i => LibAccEdNoLocal.famE w u i K)
    (fun i hi => pw_neg _ _ _ (LibAccEdNoLocal.pw_famE K w u i hw hu hi)) (fun i _ => LibAccEdNoLocal.len_famE w u i K)

end LibAccLocGen

#print axioms LibAccLocGen.len_takeP
#print axioms LibAccLocGen.takeP_eq
#print axioms LibAccLocGen.len_app
#print axioms LibAccLocGen.len_keyT
#print axioms LibAccLocGen.app_cancel
#print axioms LibAccLocGen.vmap_mix
#print axioms LibAccLocGen.vmap_out
#print axioms LibAccLocGen.ev_split
#print axioms LibAccLocGen.tpart_det
#print axioms LibAccLocGen.key_det
#print axioms LibAccLocGen.gen_block
#print axioms LibAccLocGen.touch_blocks
#print axioms LibAccLocGen.nT_cons
#print axioms LibAccLocGen.nT_sum
#print axioms LibAccLocGen.gen_sum
#print axioms LibAccLocGen.sep_sum
#print axioms LibAccLocGen.ed_no_local_gen
#print axioms LibAccLocGen.not_inj'
#print axioms LibAccLocGen.pw_neg
#print axioms LibAccLocGen.coed_no_local_gen
