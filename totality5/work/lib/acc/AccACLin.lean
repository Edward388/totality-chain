import lib.acc.AccSignFix
import lib.acc.AccGrowth
/-
  lib/acc/AccACLin.lean — T46 shared library, P vs NP cell 5' (round 359, walls W53/W58: AND/OR gates mixed in).
  Circuits with MOD_6 gates and AND/OR gates, any depth, any fan-in. Gate k is either a MOD_6 gate
  f((Σ a_j x_j + Σ_{i<k} w_i g_i) mod 6) (any f) or an AND/OR of literals (x_j = c) and earlier gates (g_i ≠ 0).
  A greedy pass fixes one free literal of each AND/OR gate to its killing value (kl, at most one per gate); on inputs
  agreeing with the fixed list every AND/OR gate either is constant or depends only on fixed literals and earlier
  gates, so all gate values are determined by the S input forms mod 6 (vecA_eq). With AccSignFix.lin_fix: a circuit
  with S gates computing MOD_5 on n bits has n < 48 (2 S + 1) (ac_lin).
    AG, andL, orL, andG, orG, evalG, vecA, ComputesAC, pickL, kl, len_kl, agr_mono, pick_and, pick_or, pick_none,
    vecA_eq, ac_lin
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccACLin
open LibMod
open LibAccMod2Affine (sw)
open LibAccLayer (lsum)
open LibAccLayGen (lsum_congr)
open LibAccGenBlocks (add6)
open LibAccSignFix (memK cK lin_fix)
open LibAccSignLinN (key12 pw_le_exp)

/-- a gate: MOD_6 gate (input weights, gate weights, function) or AND (true) / OR (false) gate on literals and
  earlier gates. -/
inductive AG where
  | md (a w f : Nat → Nat) : AG
  | ao (b : Bool) (lits : List (Prod Nat Bool)) (gs : List Nat) : AG

def andL (x : Nat → Bool) : List (Prod Nat Bool) → Bool
  | [] => true
  | q :: l => (!xor (x q.1) q.2) && andL x l

def orL (x : Nat → Bool) : List (Prod Nat Bool) → Bool
  | [] => false
  | q :: l => (!xor (x q.1) q.2) || orL x l

def andG (v : Nat → Nat) : List Nat → Bool
  | [] => true
  | i :: l => (!Nat.beq (v i) 0) && andG v l

def orG (v : Nat → Nat) : List Nat → Bool
  | [] => false
  | i :: l => (!Nat.beq (v i) 0) || orG v l

def evalG (n : Nat) (x : Nat → Bool) (k : Nat) (v : Nat → Nat) : AG → Nat
  | .md a w f => f (md 6 (sw a x n + lsum w v k))
  | .ao b lits gs => cond b (cond (andL x lits && andG v gs) 1 0) (cond (orL x lits || orG v gs) 1 0)

/-- the input form of a gate (0 for AND/OR gates). -/
def formG : AG → Nat → Nat
  | .md a _ _ => a
  | .ao _ _ _ => fun _ => 0

/-- the values of gates 0 … k − 1 (0 beyond). -/
def vecA (n : Nat) (x : Nat → Bool) (C : Nat → AG) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => fun i => cond (Nat.beq i k) (evalG n x k (vecA n x C k) (C k)) (vecA n x C k i)

def ComputesAC (n : Nat) (C : Nat → AG) (S o : Nat) : Prop :=
  ∀ x : Nat → Bool, vecA n x C S o = cond (Nat.beq (md 5 (sw (fun _ => 1) x n)) 0) 1 0

/-- the first literal whose position is not yet fixed, with its killing value. -/
def pickL (K : List (Prod Nat Bool)) (b : Bool) : List (Prod Nat Bool) → Option (Prod Nat Bool)
  | [] => none
  | q :: l => cond (memK K q.1) (pickL K b l) (some (q.1, cond b (!q.2) q.2))

def optApp (K : List (Prod Nat Bool)) : Option (Prod Nat Bool) → List (Prod Nat Bool)
  | none => K
  | some q => K ++ [q]

def klStep (K : List (Prod Nat Bool)) : AG → List (Prod Nat Bool)
  | .md _ _ _ => K
  | .ao b lits _ => optApp K (pickL K b lits)

/-- the fixed literals after gates 0 … k − 1. -/
def kl (C : Nat → AG) : Nat → List (Prod Nat Bool)
  | 0 => []
  | k + 1 => klStep (kl C k) (C k)

def Agr (K : List (Prod Nat Bool)) (x : Nat → Bool) : Prop := ∀ j, memK K j = true → x j = cK K j

theorem app_nil {B : Type} : ∀ l : List B, l ++ [] = l
  | [] => rfl
  | a :: l => by show a :: (l ++ []) = a :: l; rw [app_nil l]

theorem memK_app (M : List (Prod Nat Bool)) (j : Nat) : ∀ K, memK K j = true → memK (K ++ M) j = true
  | [], h => nomatch h
  | q :: K, h => by
    show (Nat.beq q.1 j || memK (K ++ M) j) = true
    cases hq : Nat.beq q.1 j
    · have h' : memK K j = true := by
        have t : (Nat.beq q.1 j || memK K j) = true := h
        rw [hq] at t; exact t
      rw [memK_app M j K h']; rfl
    · rfl

theorem cK_app (M : List (Prod Nat Bool)) (j : Nat) : ∀ K, memK K j = true → cK (K ++ M) j = cK K j
  | [], h => nomatch h
  | q :: K, h => by
    show cond (Nat.beq q.1 j) q.2 (cK (K ++ M) j) = cond (Nat.beq q.1 j) q.2 (cK K j)
    cases hq : Nat.beq q.1 j
    · have h' : memK K j = true := by
        have t : (Nat.beq q.1 j || memK K j) = true := h
        rw [hq] at t; exact t
      rw [cK_app M j K h']
    · rfl

theorem memK_last (q : Prod Nat Bool) : ∀ K : List (Prod Nat Bool), memK (K ++ [q]) q.1 = true
  | [] => by show (Nat.beq q.1 q.1 || false) = true; rw [beq_self]; rfl
  | p :: K => by
    show (Nat.beq p.1 q.1 || memK (K ++ [q]) q.1) = true
    rw [memK_last q K]; cases Nat.beq p.1 q.1 <;> rfl

theorem cK_last (q : Prod Nat Bool) : ∀ K : List (Prod Nat Bool), memK K q.1 = false → cK (K ++ [q]) q.1 = q.2
  | [], _ => by show cond (Nat.beq q.1 q.1) q.2 false = q.2; rw [beq_self]; rfl
  | p :: K, h => by
    have hp : Nat.beq p.1 q.1 = false := by
      cases e : Nat.beq p.1 q.1
      · rfl
      · have t : (Nat.beq p.1 q.1 || memK K q.1) = false := h
        rw [e] at t; exact t
    have hK : memK K q.1 = false := by
      have t : (Nat.beq p.1 q.1 || memK K q.1) = false := h
      rw [hp] at t; exact t
    show cond (Nat.beq p.1 q.1) p.2 (cK (K ++ [q]) q.1) = q.2
    rw [hp]; exact cK_last q K hK

theorem agr_app (K M : List (Prod Nat Bool)) (x : Nat → Bool) (h : Agr (K ++ M) x) : Agr K x := by
  intro j hj
  rw [← cK_app M j K hj]
  exact h j (memK_app M j K hj)

theorem kl_step (C : Nat → AG) (k : Nat) : ∃ M, kl C (k + 1) = kl C k ++ M := by
  show ∃ M, klStep (kl C k) (C k) = kl C k ++ M
  cases C k with
  | md a w f => exact ⟨[], (app_nil _).symm⟩
  | ao b lits gs =>
    show ∃ M, optApp (kl C k) (pickL (kl C k) b lits) = kl C k ++ M
    cases pickL (kl C k) b lits with
    | none => exact ⟨[], (app_nil _).symm⟩
    | some q => exact ⟨[q], rfl⟩

theorem len_kl (C : Nat → AG) : ∀ S, (kl C S).length ≤ S
  | 0 => Nat.le_refl 0
  | S + 1 => by
    show (klStep (kl C S) (C S)).length ≤ S + 1
    cases C S with
    | md a w f => exact Nat.le_succ_of_le (len_kl C S)
    | ao b lits gs =>
      show (optApp (kl C S) (pickL (kl C S) b lits)).length ≤ S + 1
      cases pickL (kl C S) b lits with
      | none => exact Nat.le_succ_of_le (len_kl C S)
      | some q =>
        show (kl C S ++ [q]).length ≤ S + 1
        rw [LibAccGrowth.len_app2]
        exact Nat.succ_le_succ (len_kl C S)

theorem agr_mono (C : Nat → AG) (x : Nat → Bool) : ∀ S, Agr (kl C S) x → ∀ k, k ≤ S → Agr (kl C k) x
  | 0, h, k, hk => by
    have e : k = 0 := Nat.le_antisymm hk (Nat.zero_le k)
    rw [e]; exact h
  | S + 1, h, k, hk => by
    match kl_step C S with
    | ⟨M, hM⟩ =>
      have h' : Agr (kl C S) x := agr_app _ M x (hM ▸ h)
      match Nat.lt_or_ge k (S + 1) with
      | .inl l => exact agr_mono C x S h' k (Nat.le_of_lt_succ l)
      | .inr l =>
        have e : k = S + 1 := Nat.le_antisymm hk l
        rw [e]; exact h

theorem pick_free (K : List (Prod Nat Bool)) (b : Bool) (q : Prod Nat Bool) :
    ∀ l, pickL K b l = some q → memK K q.1 = false
  | [], h => nomatch h
  | p :: l, h => by
    cases hm : memK K p.1
    · have h' : some (p.1, cond b (!p.2) p.2) = some q := by
        have t : cond (memK K p.1) (pickL K b l) (some (p.1, cond b (!p.2) p.2)) = some q := h
        rw [hm] at t; exact t
      have e := Option.some.inj h'
      rw [← e]; exact hm
    · have h' : pickL K b l = some q := by
        have t : cond (memK K p.1) (pickL K b l) (some (p.1, cond b (!p.2) p.2)) = some q := h
        rw [hm] at t; exact t
      exact pick_free K b q l h'

theorem pick_and (K : List (Prod Nat Bool)) (q : Prod Nat Bool) (x : Nat → Bool) (hx : x q.1 = q.2) :
    ∀ l, pickL K true l = some q → andL x l = false
  | [], h => nomatch h
  | p :: l, h => by
    show ((!xor (x p.1) p.2) && andL x l) = false
    cases hm : memK K p.1
    · have h' : some (p.1, !p.2) = some q := by
        have t : cond (memK K p.1) (pickL K true l) (some (p.1, cond true (!p.2) p.2)) = some q := h
        rw [hm] at t; exact t
      have e := Option.some.inj h'
      have hx' : x p.1 = !p.2 := by rw [← e] at hx; exact hx
      rw [hx']; cases p.2 <;> rfl
    · have h' : pickL K true l = some q := by
        have t : cond (memK K p.1) (pickL K true l) (some (p.1, cond true (!p.2) p.2)) = some q := h
        rw [hm] at t; exact t
      rw [pick_and K q x hx l h']; cases (!xor (x p.1) p.2) <;> rfl

theorem pick_or (K : List (Prod Nat Bool)) (q : Prod Nat Bool) (x : Nat → Bool) (hx : x q.1 = q.2) :
    ∀ l, pickL K false l = some q → orL x l = true
  | [], h => nomatch h
  | p :: l, h => by
    show ((!xor (x p.1) p.2) || orL x l) = true
    cases hm : memK K p.1
    · have h' : some (p.1, p.2) = some q := by
        have t : cond (memK K p.1) (pickL K false l) (some (p.1, cond false (!p.2) p.2)) = some q := h
        rw [hm] at t; exact t
      have e := Option.some.inj h'
      have hx' : x p.1 = p.2 := by rw [← e] at hx; exact hx
      rw [hx']; cases p.2 <;> rfl
    · have h' : pickL K false l = some q := by
        have t : cond (memK K p.1) (pickL K false l) (some (p.1, cond false (!p.2) p.2)) = some q := h
        rw [hm] at t; exact t
      rw [pick_or K q x hx l h']; cases (!xor (x p.1) p.2) <;> rfl

theorem pick_none (K : List (Prod Nat Bool)) (b : Bool) (x y : Nat → Bool) (hx : Agr K x) (hy : Agr K y) :
    ∀ l, pickL K b l = none → andL x l = andL y l ∧ orL x l = orL y l
  | [], _ => ⟨rfl, rfl⟩
  | p :: l, h => by
    cases hm : memK K p.1
    · have t : cond (memK K p.1) (pickL K b l) (some (p.1, cond b (!p.2) p.2)) = none := h
      rw [hm] at t; exact nomatch t
    · have h' : pickL K b l = none := by
        have t : cond (memK K p.1) (pickL K b l) (some (p.1, cond b (!p.2) p.2)) = none := h
        rw [hm] at t; exact t
      have ih := pick_none K b x y hx hy l h'
      have e : x p.1 = y p.1 := (hx p.1 hm).trans (hy p.1 hm).symm
      exact ⟨by show ((!xor (x p.1) p.2) && andL x l) = ((!xor (y p.1) p.2) && andL y l); rw [e, ih.1],
        by show ((!xor (x p.1) p.2) || orL x l) = ((!xor (y p.1) p.2) || orL y l); rw [e, ih.2]⟩

theorem andG_congr (v v' : Nat → Nat) (h : ∀ i, v i = v' i) : ∀ l, andG v l = andG v' l
  | [] => rfl
  | i :: l => by show ((!Nat.beq (v i) 0) && andG v l) = ((!Nat.beq (v' i) 0) && andG v' l); rw [h i, andG_congr v v' h l]

theorem orG_congr (v v' : Nat → Nat) (h : ∀ i, v i = v' i) : ∀ l, orG v l = orG v' l
  | [] => rfl
  | i :: l => by show ((!Nat.beq (v i) 0) || orG v l) = ((!Nat.beq (v' i) 0) || orG v' l); rw [h i, orG_congr v v' h l]

/-- **On inputs agreeing with the fixed literals, all gate values are determined by the input forms mod 6.** -/
theorem vecA_eq (n : Nat) (x y : Nat → Bool) (C : Nat → AG) (S : Nat) (ax : Agr (kl C S) x) (ay : Agr (kl C S) y)
    (hz : ∀ k, k < S → md 6 (sw (formG (C k)) x n) = md 6 (sw (formG (C k)) y n)) :
    ∀ k, k ≤ S → ∀ i, vecA n x C k i = vecA n y C k i
  | 0, _, _ => rfl
  | k + 1, hk, i => by
    have ih := vecA_eq n x y C S ax ay hz k (Nat.le_of_succ_le hk)
    show cond (Nat.beq i k) (evalG n x k (vecA n x C k) (C k)) (vecA n x C k i)
      = cond (Nat.beq i k) (evalG n y k (vecA n y C k) (C k)) (vecA n y C k i)
    have hz' := hz k hk
    have ak := agr_mono C x S ax (k + 1) hk
    have bk := agr_mono C y S ay (k + 1) hk
    have a0 := agr_mono C x S ax k (Nat.le_of_succ_le hk)
    have b0 := agr_mono C y S ay k (Nat.le_of_succ_le hk)
    have eg : evalG n x k (vecA n x C k) (C k) = evalG n y k (vecA n y C k) (C k) := by
      have ek : kl C (k + 1) = klStep (kl C k) (C k) := rfl
      cases hC : C k with
      | md a w f =>
        rw [hC] at hz'
        show f (md 6 (sw a x n + lsum w (vecA n x C k) k)) = f (md 6 (sw a y n + lsum w (vecA n y C k) k))
        rw [lsum_congr w _ _ ih k]
        have e6 : md 6 (sw a x n + lsum w (vecA n y C k) k) = md 6 (sw a y n + lsum w (vecA n y C k) k) :=
          add6 _ _ _ _ hz' rfl
        rw [e6]
      | ao b lits gs =>
        rw [hC] at ek
        show cond b (cond (andL x lits && andG (vecA n x C k) gs) 1 0) (cond (orL x lits || orG (vecA n x C k) gs) 1 0)
          = cond b (cond (andL y lits && andG (vecA n y C k) gs) 1 0) (cond (orL y lits || orG (vecA n y C k) gs) 1 0)
        rw [andG_congr _ _ ih gs, orG_congr _ _ ih gs]
        cases hp : pickL (kl C k) b lits with
        | none =>
          have pn := pick_none (kl C k) b x y a0 b0 lits hp
          rw [pn.1, pn.2]
        | some q =>
          have ek' : kl C (k + 1) = kl C k ++ [q] := by
            rw [ek]; show optApp (kl C k) (pickL (kl C k) b lits) = _; rw [hp]; rfl
          have fr := pick_free _ _ _ lits hp
          have qx : x q.1 = q.2 := by
            have t := ak q.1 (by rw [ek']; exact memK_last q _)
            rw [ek', cK_last q _ fr] at t; exact t
          have qy : y q.1 = q.2 := by
            have t := bk q.1 (by rw [ek']; exact memK_last q _)
            rw [ek', cK_last q _ fr] at t; exact t
          cases b with
          | true =>
            rw [pick_and _ q x qx lits hp, pick_and _ q y qy lits hp]; rfl
          | false =>
            rw [pick_or _ q x qx lits hp, pick_or _ q y qy lits hp]; rfl
    rw [eg, ih i]

/-- **A circuit of S MOD_6 and AND/OR gates (any depth, any fan-in) computing MOD_5 on n bits has
  n < 48 (2 S + 1).** -/
theorem ac_lin (n : Nat) (C : Nat → AG) (S o : Nat) (hc : ComputesAC n C S o) : n < 48 * (2 * S + 1) := by
  match Nat.lt_or_ge n (48 * (2 * S + 1)) with
  | .inl h => exact h
  | .inr h =>
    exfalso
    have hle : (kl C S).length + S ≤ 2 * S := by
      rw [show 2 * S = S + S by lib_nat]; exact Nat.add_le_add_right (len_kl C S) S
    have hp : 6 ^ ((kl C S).length + S) ≤ 6 ^ (2 * S) := by
      match Nat.le.dest hle with
      | ⟨c, hc'⟩ => rw [← hc']; exact pw_le_exp _ c
    apply lin_fix (kl C S) S (fun i => formG (C i)) (12 * (2 * S + 1)) n
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hp) (key12 (2 * S)))
      (by rw [show 12 * (2 * S + 1) * 4 = 48 * (2 * S + 1) by lib_nat]; exact h) (fun x => Nat.beq (vecA n x C S o) 1)
    · intro x
      show Nat.beq (vecA n x C S o) 1 = _
      rw [hc x]
      cases Nat.beq (md 5 (sw (fun _ => 1) x n)) 0 <;> rfl
    · intro x y hx hy hz
      show Nat.beq (vecA n x C S o) 1 = Nat.beq (vecA n y C S o) 1
      rw [vecA_eq n x y C S hx hy hz S (Nat.le_refl S) o]

end LibAccACLin

#print axioms LibAccACLin.app_nil
#print axioms LibAccACLin.memK_app
#print axioms LibAccACLin.cK_app
#print axioms LibAccACLin.memK_last
#print axioms LibAccACLin.cK_last
#print axioms LibAccACLin.agr_app
#print axioms LibAccACLin.kl_step
#print axioms LibAccACLin.len_kl
#print axioms LibAccACLin.agr_mono
#print axioms LibAccACLin.pick_free
#print axioms LibAccACLin.pick_and
#print axioms LibAccACLin.pick_or
#print axioms LibAccACLin.pick_none
#print axioms LibAccACLin.andG_congr
#print axioms LibAccACLin.orG_congr
#print axioms LibAccACLin.vecA_eq
#print axioms LibAccACLin.ac_lin
