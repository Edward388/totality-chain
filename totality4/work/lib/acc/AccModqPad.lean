/-
  lib/acc/AccModqPad.lean — T46 shared library, P vs NP cell 5' (round 278, W37 tool (d): target change). Designed to
  avoid W39/W40 (no symmetrization): works for every formula. Padding with constants: a single formula G deciding
  [|z| ≡ 0 (mod 3)] on 3 + 2m bits yields all three residue indicators [|y| ≡ r (mod 3)] on 2m bits by fixing the
  first three inputs (r = 0: 000, r = 1: 110, r = 2: 100), with one more layer and size ≤ szA G + lvA G. Hence
  (modq73_pad) a MOD 7 formula for the single language MOD_3 already needs size ≥ 7^t / 12 − lvA G − 1: this is the
  form in which a projection of Sig3Lang onto MOD_3 (window 5) plugs into AccModq73.
    cst, sP, lenL_sub, fan_sub, fanL_sub, modp_sub, modpL_sub, lv_sub, lvL_sub, ev_sP, len_app, cnt_app, pad3,
    ev_pad3, beq_md3, beq_big, modq73_pad
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModq73
import lib.acc.AccCompose

namespace LibAccModqPad
open Found.Pnp815 LibMod LibAccF3Deg LibAccFpDeg LibAccFpAp LibAccEwAF2 LibAccEwAF3 LibAccModqTarget LibAccModqLower
open LibAccCompose LibAccEwDegOps

/-- constant gates: the empty AND is true, the empty OR is false. -/
def cst (b : Bool) : AF := cond b (.andG .nil) (.orG .nil)

/-- fix the first inputs to pre, shift the rest. -/
def sP : List Bool → Nat → AF
  | [], i => .var i
  | b :: _, 0 => cst b
  | _ :: pre, i + 1 => sP pre i

mutual
theorem lenL_sub (σ : Nat → AF) : ∀ l : AFL, lenL (substL σ l) = lenL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (lenL_sub σ l)
end

mutual
theorem fan_sub (σ : Nat → AF) (K : Nat) (hK : ∀ i, FanK K (σ i)) : ∀ f : AF, FanK K f → FanK K (substA σ f)
  | .var i, _ => hK i
  | .neg f, h => fan_sub σ K hK f h
  | .andG l, h => ⟨(lenL_sub σ l).symm ▸ h.1, fanL_sub σ K hK l h.2⟩
  | .orG l, h => ⟨(lenL_sub σ l).symm ▸ h.1, fanL_sub σ K hK l h.2⟩
  | .modG _ l, h => fanL_sub σ K hK l h
theorem fanL_sub (σ : Nat → AF) (K : Nat) (hK : ∀ i, FanK K (σ i)) : ∀ l : AFL, FanKL K l → FanKL K (substL σ l)
  | .nil, _ => True.intro
  | .cons f l, h => ⟨fan_sub σ K hK f h.1, fanL_sub σ K hK l h.2⟩
end

mutual
theorem modp_sub (σ : Nat → AF) (P : Nat) (hP : ∀ i, ModPp P (σ i)) : ∀ f : AF, ModPp P f → ModPp P (substA σ f)
  | .var i, _ => hP i
  | .neg f, h => modp_sub σ P hP f h
  | .andG l, h => modpL_sub σ P hP l h
  | .orG l, h => modpL_sub σ P hP l h
  | .modG _ l, h => ⟨h.1, modpL_sub σ P hP l h.2⟩
theorem modpL_sub (σ : Nat → AF) (P : Nat) (hP : ∀ i, ModPp P (σ i)) : ∀ l : AFL, ModPpL P l → ModPpL P (substL σ l)
  | .nil, _ => True.intro
  | .cons f l, h => ⟨modp_sub σ P hP f h.1, modpL_sub σ P hP l h.2⟩
end

theorem sP_mod (P : Nat) : ∀ (pre : List Bool) (i : Nat), ModPp P (sP pre i)
  | [], _ => True.intro
  | true :: _, 0 => True.intro
  | false :: _, 0 => True.intro
  | _ :: pre, i + 1 => sP_mod P pre i

theorem sP_fan (K : Nat) : ∀ (pre : List Bool) (i : Nat), FanK K (sP pre i)
  | [], _ => True.intro
  | true :: _, 0 => ⟨Nat.zero_le K, True.intro⟩
  | false :: _, 0 => ⟨Nat.zero_le K, True.intro⟩
  | _ :: pre, i + 1 => sP_fan K pre i

theorem sP_dp : ∀ (pre : List Bool) (i : Nat), dpA (sP pre i) ≤ 1
  | [], _ => Nat.zero_le 1
  | true :: _, 0 => Nat.le_refl 1
  | false :: _, 0 => Nat.le_refl 1
  | _ :: pre, i + 1 => sP_dp pre i

theorem sP_sz : ∀ (pre : List Bool) (i : Nat), szA (sP pre i) ≤ 1
  | [], _ => Nat.zero_le 1
  | true :: _, 0 => Nat.le_refl 1
  | false :: _, 0 => Nat.le_refl 1
  | _ :: pre, i + 1 => sP_sz pre i

theorem ev_sP (y : List Bool) : ∀ (pre : List Bool) (i : Nat), evA (asgB y) (sP pre i) = asgB (pre ++ y) i
  | [], _ => rfl
  | true :: _, 0 => rfl
  | false :: _, 0 => rfl
  | _ :: pre, i + 1 => ev_sP y pre i

theorem len_app (y : List Bool) : ∀ pre : List Bool, (pre ++ y).length = pre.length + y.length
  | [] => (Nat.zero_add _).symm
  | _ :: pre => by
    show (pre ++ y).length + 1 = (pre.length + 1) + y.length
    rw [len_app y pre]; generalize pre.length = a; generalize y.length = b; lib_nat

theorem cnt_app (y : List Bool) : ∀ pre : List Bool, cntB (pre ++ y) = cntB pre + cntB y
  | [] => (Nat.zero_add _).symm
  | true :: pre => by
    show cntB (pre ++ y) + 1 = (cntB pre + 1) + cntB y
    rw [cnt_app y pre]; generalize cntB pre = a; generalize cntB y = b; lib_nat
  | false :: pre => cnt_app y pre

/-- the three paddings: r ones-count c with c ≡ −r (mod 3). -/
def pad3 : Nat → List Bool
  | 0 => [false, false, false]
  | 1 => [true, true, false]
  | _ => [true, false, false]

theorem beq_md3 (N : Nat) : ∀ r, r < 3 → Nat.beq (md 3 (cntB (pad3 r) + N)) 0 = Nat.beq (md 3 N) r := by
  have s := spec 3 N
  have hs := md_lt (by decide : 0 < 3) N
  generalize dv 3 N = a at s
  generalize md 3 N = t at s hs ⊢
  have red : ∀ c, md 3 (c + N) = md 3 (c + t) := fun c => by
    rw [s, show c + (3 * a + t) = (c + t) + 3 * a by lib_nat, md_add_mul (by decide : 0 < 3)]
  intro r hr
  rw [red]
  match t, hs with
  | t + 3, h => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero t)
  | 0, _ => match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | r + 3, h => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero r)
  | 1, _ => match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | r + 3, h => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero r)
  | 2, _ => match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | r + 3, h => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero r)

theorem beq_big (N r : Nat) : Nat.beq (md 3 N) (r + 3) = false := by
  have hs := md_lt (by decide : 0 < 3) N
  generalize md 3 N = t at hs ⊢
  match t, hs with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | t + 3, h => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero t)

/-- the residue formulas from the single formula G. -/
def resF (G : AF) : Nat → AF
  | 0 => substA (sP (pad3 0)) G
  | 1 => substA (sP (pad3 1)) G
  | 2 => substA (sP (pad3 2)) G
  | _ + 3 => .orG .nil

theorem len_pad3 : ∀ r, (pad3 r).length = 3
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem ev_pad3 (G : AF) (m : Nat)
    (hG : ∀ z : List Bool, z.length = 3 + (m + m) → evA (asgB z) G = Nat.beq (md 3 (cntB z)) 0)
    (r : Nat) (hr : r < 3) (y : List Bool) (hy : y.length = m + m) :
    evA (asgB y) (substA (sP (pad3 r)) G) = Nat.beq (md 3 (cntB y)) r := by
  rw [ev_sub, ev_congr _ _ (ev_sP y (pad3 r)) G,
    hG _ (by rw [len_app, len_pad3, hy]), cnt_app]
  exact beq_md3 _ r hr

/-- **One MOD 7 formula for MOD_3 (on 3 + 2m bits) has size ≥ 7^t / 12 − lvA − 1.** -/
theorem modq73_pad (m K t h' Sz Lv : Nat) (ht : 1 ≤ t) (G : AF)
    (hm : ModPp 7 G) (hK : FanK K G) (hd : dpA G ≤ h') (hs : szA G ≤ Sz) (hl : lvA G ≤ Lv)
    (hG : ∀ z : List Bool, z.length = 3 + (m + m) → evA (asgB z) G = Nat.beq (md 3 (cntB z)) 0)
    (hD : 16 * (((t * 6) ^ (h' + 1) + 1 + 1) * ((t * 6) ^ (h' + 1) + 1 + 1)) ≤ 3 * m + 1) :
    7 ^ t ≤ 4 * (3 * (Sz + Lv + 1)) := by
  have dsub : ∀ pre, dpA (substA (sP pre) G) ≤ h' + 1 := fun pre =>
    Nat.le_trans (dp_sub _ 1 (sP_dp pre) G) (Nat.add_le_add_right hd 1)
  have ssub : ∀ pre, szA (substA (sP pre) G) ≤ Sz + Lv + 1 := fun pre =>
    Nat.le_trans (sz_sub _ 1 (sP_sz pre) G)
      (Nat.le_trans (Nat.add_le_add hs (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _)) hl)) (Nat.le_succ _))
  refine LibAccModq73.modq73 m K t (h' + 1) (Sz + Lv + 1) ht (resF G) ?_ ?_ ?_ ?_ ?_ hD
  · intro r
    match r with
    | 0 => exact modp_sub _ 7 (sP_mod 7 _) G hm
    | 1 => exact modp_sub _ 7 (sP_mod 7 _) G hm
    | 2 => exact modp_sub _ 7 (sP_mod 7 _) G hm
    | _ + 3 => exact True.intro
  · intro r
    match r with
    | 0 => exact fan_sub _ K (sP_fan K _) G hK
    | 1 => exact fan_sub _ K (sP_fan K _) G hK
    | 2 => exact fan_sub _ K (sP_fan K _) G hK
    | _ + 3 => exact ⟨Nat.zero_le K, True.intro⟩
  · intro r
    match r with
    | 0 => exact dsub _
    | 1 => exact dsub _
    | 2 => exact dsub _
    | _ + 3 => exact Nat.succ_le_succ (Nat.zero_le h')
  · intro r
    match r with
    | 0 => exact ssub _
    | 1 => exact ssub _
    | 2 => exact ssub _
    | _ + 3 => exact Nat.succ_le_succ (Nat.zero_le _)
  · intro r y hy
    match r with
    | 0 => exact ev_pad3 G m hG 0 (by decide) y hy
    | 1 => exact ev_pad3 G m hG 1 (by decide) y hy
    | 2 => exact ev_pad3 G m hG 2 (by decide) y hy
    | r + 3 => exact (beq_big (cntB y) r).symm

end LibAccModqPad

#print axioms LibAccModqPad.lenL_sub
#print axioms LibAccModqPad.fan_sub
#print axioms LibAccModqPad.fanL_sub
#print axioms LibAccModqPad.modp_sub
#print axioms LibAccModqPad.modpL_sub
#print axioms LibAccModqPad.sP_mod
#print axioms LibAccModqPad.sP_fan
#print axioms LibAccModqPad.sP_dp
#print axioms LibAccModqPad.sP_sz
#print axioms LibAccModqPad.ev_sP
#print axioms LibAccModqPad.len_app
#print axioms LibAccModqPad.cnt_app
#print axioms LibAccModqPad.beq_md3
#print axioms LibAccModqPad.beq_big
#print axioms LibAccModqPad.len_pad3
#print axioms LibAccModqPad.ev_pad3
#print axioms LibAccModqPad.modq73_pad
