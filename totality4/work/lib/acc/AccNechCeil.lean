/-
  lib/acc/AccNechCeil.lean — T46 shared library, P vs NP cell 5' (wall W4 of work/PNP_MAG.md): the Nechiporuk ceiling.
  For any F reading only variables below n and any block inB, a list of outside assignments whose subfunctions of F on
  the block are pairwise different has length at most 2^(outside variables below n) and at most 2^(2^(block variables
  below n)). So log #sub_i ≤ min(n − b_i, 2^{b_i}) and the Nechiporuk measure Σ_i log #sub_i is at most about 2n²/log n
  for every function: the method (AccNechCount, AccNechED) cannot give more than n²/log n leaves.
    rdIn, rdOut, plc, plc_agree, out_agree     reading and placing the block / outside bits
    key_pigeon                                 pairwise different keys in {0,1}^m: at most 2^m of them
    ceil_out, ceil_in, nech_ceiling            the two bounds
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNechED

namespace LibAccNechCeil
open Found.Pnp815 LibAccNechAF LibAccNechSep LibAccNechCount LibAccNechED LibAccPrimeList LibAccCertPos

section
variable (inB : Nat → Bool)

def cntIn : Nat → Nat
  | 0 => 0
  | k + 1 => cntIn k + cond (inB k) 1 0

def cntOut : Nat → Nat
  | 0 => 0
  | k + 1 => cntOut k + cond (inB k) 0 1

def rdIn (y : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => cond (inB k) (y k :: rdIn y k) (rdIn y k)

def rdOut (z : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => cond (inB k) (rdOut z k) (z k :: rdOut z k)

def hdB : List Bool → Bool
  | [] => false
  | b :: _ => b

def tlB : List Bool → List Bool
  | [] => []
  | _ :: l => l

def plc (s : List Bool) : Nat → Nat → Bool
  | 0 => fun _ => false
  | k + 1 => cond (inB k) (fun p => cond (Nat.beq p k) (hdB s) (plc (tlB s) k p)) (plc s k)

theorem len_rdIn (y : Nat → Bool) : ∀ k, (rdIn inB y k).length = cntIn inB k
  | 0 => rfl
  | k + 1 => by
    show (cond (inB k) (y k :: rdIn inB y k) (rdIn inB y k)).length = cntIn inB k + cond (inB k) 1 0
    cases inB k with
    | true => exact congrArg Nat.succ (len_rdIn y k)
    | false => exact len_rdIn y k

theorem len_rdOut (z : Nat → Bool) : ∀ k, (rdOut inB z k).length = cntOut inB k
  | 0 => rfl
  | k + 1 => by
    show (cond (inB k) (rdOut inB z k) (z k :: rdOut inB z k)).length = cntOut inB k + cond (inB k) 0 1
    cases inB k with
    | true => exact len_rdOut z k
    | false => exact congrArg Nat.succ (len_rdOut z k)

theorem lt_of_lt_succ_ne {p k : Nat} (h : p < k + 1) (hne : p ≠ k) : p < k :=
  match Nat.le.dest (Nat.le_of_lt_succ h) with
  | ⟨0, e⟩ => absurd e hne
  | ⟨d + 1, e⟩ => Nat.le.intro (show p + 1 + d = k by rw [← e]; generalize p = a; generalize d = c; lib_nat)

theorem ne_of_inB {p k : Nat} (hp : inB p = true) (hk : inB k = false) : p ≠ k := fun e => by
  rw [e, hk] at hp; exact Bool.noConfusion hp

theorem plc_agree (y : Nat → Bool) : ∀ k p, p < k → inB p = true → plc inB (rdIn inB y k) k p = y p
  | 0, p, h, _ => absurd h (Nat.not_lt_zero p)
  | k + 1, p, h, hp => by
    show cond (inB k) (fun p => cond (Nat.beq p k) (hdB (rdIn inB y (k + 1))) (plc inB (tlB (rdIn inB y (k + 1))) k p))
      (plc inB (rdIn inB y (k + 1)) k) p = y p
    cases hk : inB k with
    | true =>
      show cond (Nat.beq p k) (hdB (cond (inB k) (y k :: rdIn inB y k) (rdIn inB y k)))
        (plc inB (tlB (cond (inB k) (y k :: rdIn inB y k) (rdIn inB y k))) k p) = y p
      rw [hk]
      cases hb : Nat.beq p k with
      | true => rw [Nat.eq_of_beq_eq_true hb]; rfl
      | false =>
        have hne : p ≠ k := fun e => by rw [e, LibMod.beq_self] at hb; exact Bool.noConfusion hb
        exact plc_agree y k p (lt_of_lt_succ_ne h hne) hp
    | false =>
      show plc inB (cond (inB k) (y k :: rdIn inB y k) (rdIn inB y k)) k p = y p
      rw [hk]
      exact plc_agree y k p (lt_of_lt_succ_ne h (ne_of_inB inB hp hk)) hp

theorem out_agree (z1 z2 : Nat → Bool) : ∀ k, rdOut inB z1 k = rdOut inB z2 k → ∀ p, p < k → inB p = false → z1 p = z2 p
  | 0, _, p, h, _ => absurd h (Nat.not_lt_zero p)
  | k + 1, e, p, h, hp => by
    have e' : cond (inB k) (rdOut inB z1 k) (z1 k :: rdOut inB z1 k) = cond (inB k) (rdOut inB z2 k) (z2 k :: rdOut inB z2 k) := e
    cases hk : inB k with
    | true =>
      rw [hk] at e'
      have hne : p ≠ k := fun ep => by rw [ep, hk] at hp; exact Bool.noConfusion hp
      exact out_agree z1 z2 k e' p (lt_of_lt_succ_ne h hne) hp
    | false =>
      rw [hk] at e'
      have hc := List.cons.inj e'
      match Nat.decEq p k with
      | isTrue ep => rw [ep]; exact hc.1
      | isFalse ep => exact out_agree z1 z2 k hc.2 p (lt_of_lt_succ_ne h ep) hp

end

def code2 : List Bool → Nat
  | [] => 0
  | b :: l => cond b 1 0 + 2 * code2 l

theorem c10_lt (b : Bool) : cond b 1 0 < 2 := by cases b <;> decide

theorem code2_inj : ∀ a b : List Bool, a.length = b.length → code2 a = code2 b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => Nat.noConfusion hl
  | _ :: _, [], hl, _ => Nat.noConfusion hl
  | x :: a, y :: b, hl, h => by
    have hu := dm_uniq 2 (code2 a) (code2 b) _ _ (c10_lt x) (c10_lt y) h
    have hx : x = y := by
      have e := hu.1
      cases x <;> cases y
      · rfl
      · exact absurd e (by decide)
      · exact absurd e (by decide)
      · rfl
    rw [hx, code2_inj a b (Nat.succ.inj hl) hu.2]

theorem code2_lt : ∀ a : List Bool, code2 a + 1 ≤ 2 ^ a.length
  | [] => Nat.le_refl 1
  | x :: a => by
    have ih := code2_lt a
    show cond x 1 0 + 2 * code2 a + 1 ≤ 2 ^ a.length * 2
    have hx : cond x 1 0 + 1 ≤ 2 := c10_lt x
    have e1 : cond x 1 0 + 2 * code2 a + 1 = (cond x 1 0 + 1) + 2 * code2 a := by
      generalize cond x 1 0 = c; generalize code2 a = d; lib_nat
    have e2 : 2 + 2 * code2 a = 2 * (code2 a + 1) := by generalize code2 a = d; lib_nat
    rw [e1, Nat.mul_comm (2 ^ a.length)]
    exact Nat.le_trans (Nat.add_le_add_right hx _) (Nat.le_trans (Nat.le_of_eq e2) (Nat.mul_le_mul_left 2 ih))

/-- **Pigeonhole on keys**: if R-related elements have different keys in {0,1}^m, a pairwise R list has ≤ 2^m entries. -/
theorem key_pigeon {α : Type} (R : α → α → Prop) (key : α → List Bool) (m : Nat) (hk : ∀ a, (key a).length = m)
    (hd : ∀ a b, R a b → key a ≠ key b) (l : List α) (hp : PW R l) : l.length ≤ 2 ^ m := by
  have hpw : PW (fun a b => a ≠ b) (LibAccMcsp.mapB (fun a => code2 (key a)) l) :=
    pw_map _ _ _ (fun a b h e => hd a b h (code2_inj _ _ ((hk a).trans (hk b).symm) e)) l hp
  have hz : ∀ a, code2 (key a) < 2 ^ m := fun a => by
    have := code2_lt (key a); rw [hk a] at this; exact this
  have hpg := pigeon _ _ (dist_of_pw _ hpw) (sub_map _ _ hz l)
  rw [len_map, len_rng] at hpg
  exact hpg

def Sub (inB : Nat → Bool) (F : (Nat → Bool) → Bool) (z1 z2 : Nat → Bool) : Prop :=
  ∃ y, F (mix inB y z1) ≠ F (mix inB y z2)

/-- **Outside bound**: at most 2^(outside variables below n) different subfunctions. -/
theorem ceil_out (inB : Nat → Bool) (F : (Nat → Bool) → Bool) (n : Nat)
    (hF : ∀ x x', (∀ p, p < n → x p = x' p) → F x = F x') (Zs : List (Nat → Bool)) (hp : PW (Sub inB F) Zs) :
    Zs.length ≤ 2 ^ cntOut inB n :=
  key_pigeon (Sub inB F) (fun z => rdOut inB z n) _ (fun z => len_rdOut inB z n)
    (fun z1 z2 h e => match h with
      | ⟨y, hy⟩ => hy (hF _ _ (fun p hpn => by
          show cond (inB p) (y p) (z1 p) = cond (inB p) (y p) (z2 p)
          cases hb : inB p with
          | true => rfl
          | false => exact out_agree inB z1 z2 n e p hpn hb))) Zs hp

theorem mem_allB : ∀ s : List Bool, LibAccMcsp.Mem s (allB s.length)
  | [] => Or.inl rfl
  | false :: s => LibAccMcsp.mem_app_l _ _ _ (LibAccMcsp.mem_map (fun a => false :: a) s _ (mem_allB s))
  | true :: s => LibAccMcsp.mem_app_r _ _ _ (LibAccMcsp.mem_map (fun a => true :: a) s _ (mem_allB s))

theorem map_eq_mem {α β : Type} (f g : α → β) : ∀ l : List α, LibAccMcsp.mapB f l = LibAccMcsp.mapB g l →
    ∀ a, LibAccMcsp.Mem a l → f a = g a
  | [], _, _, h => nomatch h
  | _ :: l, e, a, h => by
    have hc := List.cons.inj e
    match h with
    | Or.inl ea => rw [ea]; exact hc.1
    | Or.inr h' => exact map_eq_mem f g l hc.2 a h'

theorem len_mapB {α β : Type} (f : α → β) : ∀ l : List α, (LibAccMcsp.mapB f l).length = l.length := len_map f

/-- **Inside bound**: at most 2^(2^(block variables below n)) different subfunctions. -/
theorem ceil_in (inB : Nat → Bool) (F : (Nat → Bool) → Bool) (n : Nat)
    (hF : ∀ x x', (∀ p, p < n → x p = x' p) → F x = F x') (Zs : List (Nat → Bool)) (hp : PW (Sub inB F) Zs) :
    Zs.length ≤ 2 ^ (2 ^ cntIn inB n) := by
  have hag : ∀ y z, F (mix inB y z) = F (mix inB (plc inB (rdIn inB y n) n) z) := fun y z =>
    hF _ _ (fun p hpn => by
      show cond (inB p) (y p) (z p) = cond (inB p) (plc inB (rdIn inB y n) n p) (z p)
      cases hb : inB p with
      | true => exact (plc_agree inB y n p hpn hb).symm
      | false => rfl)
  refine key_pigeon (Sub inB F) (fun z => LibAccMcsp.mapB (fun s => F (mix inB (plc inB s n) z)) (allB (cntIn inB n))) _
    (fun z => (len_mapB _ _).trans (len_allB _)) (fun z1 z2 h e => ?_) Zs hp
  match h with
  | ⟨y, hy⟩ =>
    have hm : LibAccMcsp.Mem (rdIn inB y n) (allB (cntIn inB n)) := by
      have := mem_allB (rdIn inB y n); rw [len_rdIn] at this; exact this
    exact hy ((hag y z1).trans ((map_eq_mem _ _ _ e _ hm).trans (hag y z2).symm))

/-- **Nechiporuk ceiling** (W4): both bounds at once. -/
theorem nech_ceiling (inB : Nat → Bool) (F : (Nat → Bool) → Bool) (n : Nat)
    (hF : ∀ x x', (∀ p, p < n → x p = x' p) → F x = F x') (Zs : List (Nat → Bool)) (hp : PW (Sub inB F) Zs) :
    Zs.length ≤ 2 ^ cntOut inB n ∧ Zs.length ≤ 2 ^ (2 ^ cntIn inB n) :=
  ⟨ceil_out inB F n hF Zs hp, ceil_in inB F n hF Zs hp⟩

end LibAccNechCeil

#print axioms LibAccNechCeil.len_rdIn
#print axioms LibAccNechCeil.len_rdOut
#print axioms LibAccNechCeil.lt_of_lt_succ_ne
#print axioms LibAccNechCeil.ne_of_inB
#print axioms LibAccNechCeil.plc_agree
#print axioms LibAccNechCeil.out_agree
#print axioms LibAccNechCeil.c10_lt
#print axioms LibAccNechCeil.code2_inj
#print axioms LibAccNechCeil.code2_lt
#print axioms LibAccNechCeil.key_pigeon
#print axioms LibAccNechCeil.ceil_out
#print axioms LibAccNechCeil.mem_allB
#print axioms LibAccNechCeil.map_eq_mem
#print axioms LibAccNechCeil.len_mapB
#print axioms LibAccNechCeil.ceil_in
#print axioms LibAccNechCeil.nech_ceiling
