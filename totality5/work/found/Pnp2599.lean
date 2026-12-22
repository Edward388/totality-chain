/-
  T330 piece 2599. found/Pnp2599 -- W53 correction, piece R1'': monomials in negated inputs as XORs of MOD_3 gates
  of the gate model.
  IKK eq. (1) (arXiv:2106.02947; original checked) counts zeros, so the monomials are ANDs of negated inputs. For an
  index list S in Pnp2595.sub n (s + 1) and a coefficient vector b, negation turns sS b (not x) S into
  tot b S + 2 sS b x S mod 3 (neg_mod), and sS b x S is the gate-model sum lsum (restr S b) x n (lsum_restr). Hence
  the gate list gsM n S (one MOD_3 gate per b in bvL S, coefficients 2 restr S b, accepting value v iff
  tot b S + v is not 0 mod 3) has XOR equal to AND over S of the negated inputs (xorG_gsM); there are 2^s gates
  (len_gsM) and each gate has period 3 in v (per_gsM).
    * memB, restr, tot, neg_sum, neg_mod, mem_map', allLt_memB, sub_props, sS_congr, lsum_restr, lsum_scale, gate,
      gsM, xorG_map', xorG_gsM, len_gsM, per_gsM.
  CIC dependence: none.
-/
import found.Pnp2598
namespace Found.Pnp2599
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate gval xorG)
open Found.Pnp2593 (xorB xorB_congr xorB_map f3 len_map')
open Found.Pnp2595 (andL sub)
open Found.Pnp2597 (bvL sS Desc AllLt and_xorL len_bvL allLt_mono)

def memB (i : Nat) : List Nat -> Bool
  | [] => false
  | j :: S => Nat.beq i j || memB i S

def restr (S : List Nat) (b : Nat -> Nat) : Nat -> Nat := fun i => cond (memB i S) (b i) 0

def tot (b : Nat -> Nat) : List Nat -> Nat
  | [] => 0
  | i :: S => b i + tot b S

theorem neg_sum (b : Nat -> Nat) (x : Nat -> Bool) : forall S : List Nat,
    sS b (fun i => !x i) S + sS b x S = tot b S
  | [] => rfl
  | i :: S => by
    have ih := neg_sum b x S
    show cond (!x i) (b i) 0 + sS b (fun i => !x i) S + (cond (x i) (b i) 0 + sS b x S) = b i + tot b S
    rw [<- ih]
    cases x i with
    | false => show b i + _ + (0 + _) = _; lib_nat
    | true => show 0 + _ + (b i + _) = _; lib_nat

theorem neg_mod (b : Nat -> Nat) (x : Nat -> Bool) (S : List Nat) :
    md 3 (sS b (fun i => !x i) S) = md 3 (tot b S + 2 * sS b x S) := by
  rw [<- neg_sum b x S, <- LibMod.md_add_mul (Nat.succ_pos 2) (sS b (fun i => !x i) S) (sS b x S)]
  have e : sS b (fun i => !x i) S + 3 * sS b x S = sS b (fun i => !x i) S + sS b x S + 2 * sS b x S := by lib_nat
  rw [e]

theorem mem_map' {A B : Type} (f : A -> B) (b : B) : forall l : List A, List.Mem b (l.map f) ->
    Exists fun a => List.Mem a l /\ b = f a
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h2 => obtain ⟨a', hm, e⟩ := mem_map' f b l h2; exact ⟨a', List.Mem.tail _ hm, e⟩

theorem allLt_memB (n : Nat) : forall S : List Nat, AllLt n S -> memB n S = false
  | [], _ => rfl
  | j :: S, h => by
    show (Nat.beq n j || memB n S) = false
    rw [Found.Pnp2587.beq_ne' (fun e => Nat.lt_irrefl n (by have h1 := h.1; rw [<- e] at h1; exact h1)), allLt_memB n S h.2]; rfl

/-- Lists of sub n s are descending and below n. -/
theorem sub_props : forall (n s : Nat) (S : List Nat), List.Mem S (sub n s) -> Desc S /\ AllLt n S
  | n, 0, S, h => by
    have h' : List.Mem S [[]] := by cases n <;> exact h
    cases h' with
    | head => exact ⟨trivial, trivial⟩
    | tail _ h2 => exact nomatch h2
  | 0, _ + 1, _, h => nomatch h
  | n + 1, s + 1, S, h => by
    cases Found.Pnp2592.mem_app_or (sub n (s + 1)) _ h with
    | inl h1 =>
      obtain ⟨hd, ha⟩ := sub_props n (s + 1) S h1
      exact ⟨hd, allLt_mono n (n + 1) (Nat.le_succ n) S ha⟩
    | inr h1 =>
      obtain ⟨S', hm, e⟩ := mem_map' (fun S => n :: S) S (sub n s) h1
      obtain ⟨hd, ha⟩ := sub_props n s S' hm
      rw [e]
      refine ⟨?_, ⟨Nat.lt_succ_self n, allLt_mono n (n + 1) (Nat.le_succ n) S' ha⟩⟩
      cases S' with
      | nil => trivial
      | cons j S'' => exact ⟨ha.1, hd⟩

theorem sS_congr (b c : Nat -> Nat) (x : Nat -> Bool) : forall S : List Nat, (forall i, memB i S = true -> b i = c i) ->
    sS b x S = sS c x S
  | [], _ => rfl
  | i :: S, h => by
    show cond (x i) (b i) 0 + sS b x S = cond (x i) (c i) 0 + sS c x S
    rw [h i (by show (Nat.beq i i || memB i S) = true; rw [Found.Pnp2565.beq_self]; rfl),
      sS_congr b c x S (fun j hj => h j (by show (Nat.beq j i || memB j S) = true; rw [hj]; cases Nat.beq j i <;> rfl))]

/-- **On lists of sub n s the gate-model sum of the restricted vector is sS.** -/
theorem lsum_restr (b : Nat -> Nat) (x : Nat -> Bool) : forall (n s : Nat) (S : List Nat), List.Mem S (sub n s) ->
    lsum (restr S b) x n = sS b x S
  | 0, 0, S, h => by
    cases h with
    | head => rfl
    | tail _ h2 => exact nomatch h2
  | 0, _ + 1, _, h => nomatch h
  | n + 1, s, S, h => by
    have hA := (sub_props (n + 1) s S h).2
    show lsum (restr S b) x n + cond (x n) (restr S b n) 0 = sS b x S
    cases s with
    | zero =>
      cases h with
      | head =>
        show lsum (restr [] b) x n + cond (x n) 0 0 = 0
        rw [lsum_restr b x n 0 [] (by cases n <;> exact List.Mem.head _)]; cases x n <;> rfl
      | tail _ h2 => exact nomatch h2
    | succ s =>
      cases Found.Pnp2592.mem_app_or (sub n (s + 1)) _ h with
      | inl h1 =>
        have hn : restr S b n = 0 := by
          show cond (memB n S) (b n) 0 = 0
          rw [allLt_memB n S (sub_props n (s + 1) S h1).2]; rfl
        rw [hn, lsum_restr b x n (s + 1) S h1]; cases x n <;> rfl
      | inr h1 =>
        obtain ⟨S', hm, e⟩ := mem_map' (fun S => n :: S) S (sub n s) h1
        have hA' := (sub_props n s S' hm).2
        rw [e]
        have hc : lsum (restr (n :: S') b) x n = lsum (restr S' b) x n :=
          Found.Pnp2593.lsum_cA _ _ x n (fun i hi => by
            show cond (Nat.beq i n || memB i S') (b i) 0 = cond (memB i S') (b i) 0
            rw [Found.Pnp2587.beq_ne' (Nat.ne_of_lt hi)]; rfl)
        have hn : restr (n :: S') b n = b n := by
          show cond (Nat.beq n n || memB n S') (b n) 0 = b n
          rw [Found.Pnp2565.beq_self]; rfl
        rw [hc, hn, lsum_restr b x n s S' hm]
        show sS b x S' + cond (x n) (b n) 0 = cond (x n) (b n) 0 + sS b x S'
        exact Nat.add_comm _ _

theorem lsum_scale (c : Nat -> Nat) (x : Nat -> Bool) : forall n, lsum (fun i => 2 * c i) x n = 2 * lsum c x n
  | 0 => rfl
  | n + 1 => by
    show lsum (fun i => 2 * c i) x n + cond (x n) (2 * c n) 0 = 2 * (lsum c x n + cond (x n) (c n) 0)
    rw [lsum_scale c x n]
    cases x n with
    | false => show 2 * lsum c x n + 0 = 2 * (lsum c x n + 0); rfl
    | true => show 2 * lsum c x n + 2 * c n = 2 * (lsum c x n + c n); lib_nat

/-- One MOD_3 gate of the monomial over S for coefficient vector b. -/
def gate (S : List Nat) (b : Nat -> Nat) : Gate := (fun i => 2 * restr S b i, fun v => f3 (tot b S + v))

def gsM (S : List Nat) : List Gate := (bvL S).map (gate S)

theorem xorG_map' (n : Nat) (x : Nat -> Bool) (S : List Nat) : forall l : List (Nat -> Nat),
    xorG n (l.map (gate S)) x = xorB (fun b => gval n (gate S b) x) l
  | [] => rfl
  | b :: l => by show xor _ (xorG n (l.map _) x) = _; rw [xorG_map' n x S l]; rfl

/-- **The XOR of the gates gsM S is AND over S of the negated inputs.** -/
theorem xorG_gsM (n s : Nat) (S : List Nat) (h : List.Mem S (sub n (s + 1))) (x : Nat -> Bool) :
    xorG n (gsM S) x = andL (fun i => !x i) S := by
  obtain ⟨hd, _⟩ := sub_props n (s + 1) S h
  cases S with
  | nil =>
    apply False.elim
    have hl : forall (m t : Nat), List.Mem ([] : List Nat) (sub m (t + 1)) -> False := fun m => by
      induction m with
      | zero => intro t h0; exact nomatch h0
      | succ m ih =>
        intro t h0
        cases Found.Pnp2592.mem_app_or (sub m (t + 1)) _ h0 with
        | inl h1 => exact ih t h1
        | inr h1 => obtain ⟨_, _, e⟩ := mem_map' (fun S => m :: S) [] _ h1; cases e
    exact hl n s h
  | cons i S' =>
    unfold gsM
    rw [xorG_map']
    rw [xorB_congr (fun b => gval n (gate (i :: S') b) x) (fun b => f3 (sS b (fun j => !x j) (i :: S'))) (fun b => by
      show f3 (tot b (i :: S') + lsum (fun j => 2 * restr (i :: S') b j) x n) = f3 (sS b (fun j => !x j) (i :: S'))
      rw [lsum_scale, lsum_restr b x n (s + 1) (i :: S') h]
      show (!(Nat.beq (md 3 (tot b (i :: S') + 2 * sS b x (i :: S'))) 0)) = !(Nat.beq (md 3 (sS b (fun j => !x j) (i :: S'))) 0)
      rw [neg_mod]) _]
    exact and_xorL (fun j => !x j) i S' hd

theorem len_gsM (n s : Nat) (S : List Nat) (h : List.Mem S (sub n (s + 1))) : (gsM S).length = 2 ^ s := by
  unfold gsM
  rw [len_map']
  have hlen : forall (m t : Nat) (T : List Nat), List.Mem T (sub m t) -> T.length = t := fun m => by
    induction m with
    | zero =>
      intro t T h0
      cases t with
      | zero => cases h0 with
        | head => rfl
        | tail _ h2 => exact nomatch h2
      | succ t => exact nomatch h0
    | succ m ih =>
      intro t T h0
      cases t with
      | zero => cases h0 with
        | head => rfl
        | tail _ h2 => exact nomatch h2
      | succ t =>
        cases Found.Pnp2592.mem_app_or (sub m (t + 1)) _ h0 with
        | inl h1 => exact ih (t + 1) T h1
        | inr h1 =>
          obtain ⟨T', hm, e⟩ := mem_map' (fun S => m :: S) T _ h1
          rw [e]; show T'.length + 1 = t + 1; rw [ih t T' hm]
  have hS := hlen n (s + 1) S h
  cases S with
  | nil => exact absurd hS (Nat.noConfusion)
  | cons i S' =>
    rw [len_bvL]
    have : S'.length = s := Nat.succ.inj hS
    rw [this]

theorem per_gsM (S : List Nat) (b : Nat -> Nat) (v : Nat) : (gate S b).2 (v + 3) = (gate S b).2 v := by
  show f3 (tot b S + (v + 3)) = f3 (tot b S + v)
  have e : tot b S + (v + 3) = tot b S + v + 3 := by lib_nat
  rw [e]; exact Found.Pnp2593.per_f3 _

end Found.Pnp2599

#print axioms Found.Pnp2599.neg_sum
#print axioms Found.Pnp2599.neg_mod
#print axioms Found.Pnp2599.mem_map'
#print axioms Found.Pnp2599.allLt_memB
#print axioms Found.Pnp2599.sub_props
#print axioms Found.Pnp2599.sS_congr
#print axioms Found.Pnp2599.lsum_restr
#print axioms Found.Pnp2599.lsum_scale
#print axioms Found.Pnp2599.xorG_map'
#print axioms Found.Pnp2599.xorG_gsM
#print axioms Found.Pnp2599.len_gsM
#print axioms Found.Pnp2599.per_gsM
