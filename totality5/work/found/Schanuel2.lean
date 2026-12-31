/-
  T210 slice L4b. found/Schanuel2 — the gluing (sheaf) condition of the
  atomic topology for the support presheaf S ↦ X_S of a nominal set:
    X_S ∩ X_T = X_{S ∩ T}.
  Supports are taken in the swapping form (Gabbay–Pitts): S supports x when
  every transposition (a b) with a, b ∉ S fixes x; a permutation-support is
  a swap-support (perm_to_swap), and swap-supports are closed under
  intersection (swap_inter), using the identity (a b) = (a c)(b c)(a c) for a
  fresh c.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Schanuel

namespace Found

namespace Nom

/-! ## decidable equality and membership by hand -/

def beq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => beq a b

theorem beq_true : (a b : Nat) → beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (beq_true a b h)

theorem beq_false : (a b : Nat) → beq a b = false → a ≠ b
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, _ => fun e => Nat.noConfusion e
  | _ + 1, 0, _ => fun e => Nat.noConfusion e
  | a + 1, b + 1, h => fun e => beq_false a b h (Nat.succ.inj e)

theorem beq_refl : (a : Nat) → beq a a = true
  | 0 => rfl
  | a + 1 => beq_refl a

/-- transposition (a b) -/
def swf (a b x : Nat) : Nat :=
  match beq x a with
  | true => b
  | false => match beq x b with
    | true => a
    | false => x

theorem swf_a (a b : Nat) : swf a b a = b := by
  unfold swf
  rw [beq_refl]

theorem swf_b (a b : Nat) : swf a b b = a := by
  unfold swf
  cases h : beq b a with
  | true => exact beq_true _ _ h
  | false =>
    show (match beq b b with | true => a | false => b) = a
    rw [beq_refl]

theorem swf_other (a b x : Nat) (ha : x ≠ a) (hb : x ≠ b) : swf a b x = x := by
  unfold swf
  cases h1 : beq x a with
  | true => exact absurd (beq_true _ _ h1) ha
  | false =>
    cases h2 : beq x b with
    | true => exact absurd (beq_true _ _ h2) hb
    | false => rfl

theorem swf_invol (a b x : Nat) : swf a b (swf a b x) = x := by
  cases h1 : beq x a with
  | true => rw [beq_true _ _ h1, swf_a, swf_b]
  | false =>
    cases h2 : beq x b with
    | true => rw [beq_true _ _ h2, swf_b, swf_a]
    | false => rw [swf_other a b x (beq_false _ _ h1) (beq_false _ _ h2),
        swf_other a b x (beq_false _ _ h1) (beq_false _ _ h2)]

def swap (a b : Nat) : Perm := ⟨swf a b, swf a b, swf_invol a b, swf_invol a b⟩

def SwapSupp (N : NSet) (S : List Nat) (x : N.X) : Prop :=
  ∀ a b, ¬ a ∈ S → ¬ b ∈ S → N.act (swap a b) x = x

theorem perm_to_swap (N : NSet) (S : List Nat) (x : N.X) (h : Supports N S x) : SwapSupp N S x :=
  fun a b ha hb => h _ (fun c m => swf_other a b c (fun e => ha (e ▸ m)) (fun e => hb (e ▸ m)))

def memb (a : Nat) : List Nat → Bool
  | [] => false
  | b :: L => match beq a b with
    | true => true
    | false => memb a L

theorem memb_true (a : Nat) : (L : List Nat) → memb a L = true → a ∈ L
  | [], h => Bool.noConfusion h
  | b :: L, h => by
    unfold memb at h
    cases e : beq a b with
    | true => rw [beq_true _ _ e]; exact .head _
    | false => rw [e] at h; exact .tail _ (memb_true a L h)

theorem memb_false (a : Nat) : (L : List Nat) → memb a L = false → ¬ a ∈ L
  | [], _ => fun m => nomatch m
  | b :: L, h => by
    unfold memb at h
    cases e : beq a b with
    | true => rw [e] at h; exact Bool.noConfusion h
    | false =>
      rw [e] at h
      intro m
      cases m with
      | head => exact beq_false _ _ e rfl
      | tail _ m' => exact memb_false a L h m'

def inter (T : List Nat) : List Nat → List Nat
  | [] => []
  | a :: S => match memb a T with
    | true => a :: inter T S
    | false => inter T S

theorem mem_inter (T : List Nat) {a : Nat} (hT : a ∈ T) : (S : List Nat) → a ∈ S → a ∈ inter T S
  | [], m => nomatch m
  | b :: S, m => by
    unfold inter
    cases e : memb b T with
    | true =>
      cases m with
      | head => exact .head _
      | tail _ m' => exact .tail _ (mem_inter T hT S m')
    | false =>
      cases m with
      | head => exact absurd hT (memb_false _ _ e)
      | tail _ m' => exact mem_inter T hT S m'

def sumL : List Nat → Nat
  | [] => 0
  | a :: L => a + sumL L

theorem le_sumL : (L : List Nat) → {a : Nat} → a ∈ L → a ≤ sumL L
  | [], _, m => nomatch m
  | b :: L, _, m => by
    cases m with
    | head => exact Nat.le_add_right _ _
    | tail _ m' => exact Nat.le_trans (le_sumL L m') (Nat.le_add_left _ _)

theorem fresh_not (L : List Nat) : ¬ (sumL L + 1) ∈ L :=
  fun m => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_sumL L m))

/-- (a b) = (a c)(b c)(a c) pointwise, for distinct a, b, c -/
theorem three_swaps (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Nat) :
    swf a b x = swf a c (swf b c (swf a c x)) := by
  cases h1 : beq x a with
  | true =>
    rw [beq_true _ _ h1, swf_a, swf_a, swf_b, swf_other a c b (fun e => hab e.symm) hbc]
  | false =>
    cases h2 : beq x b with
    | true =>
      rw [beq_true _ _ h2, swf_b, swf_other a c b (fun e => hab e.symm) hbc, swf_a, swf_b]
    | false =>
      cases h3 : beq x c with
      | true =>
        rw [beq_true _ _ h3, swf_b, swf_other b c a hab hac, swf_a,
          swf_other a b c (fun e => hac e.symm) (fun e => hbc e.symm)]
      | false =>
        have n1 := beq_false _ _ h1
        have n2 := beq_false _ _ h2
        have n3 := beq_false _ _ h3
        rw [swf_other a b x n1 n2, swf_other a c x n1 n3, swf_other b c x n2 n3, swf_other a c x n1 n3]

theorem swap_comm (a b x : Nat) : swf a b x = swf b a x := by
  cases h1 : beq x a with
  | true => rw [beq_true _ _ h1, swf_a, swf_b]
  | false =>
    cases h2 : beq x b with
    | true => rw [beq_true _ _ h2, swf_b, swf_a]
    | false => rw [swf_other a b x (beq_false _ _ h1) (beq_false _ _ h2),
        swf_other b a x (beq_false _ _ h2) (beq_false _ _ h1)]

/-- the mixed case: p ∈ S∖T, q ∉ S -/
theorem mixed (N : NSet) (hc : ActComp N) (S T : List Nat) (x : N.X)
    (hS : SwapSupp N S x) (hT : SwapSupp N T x) (p q : Nat) (hpS : p ∈ S) (hpT : ¬ p ∈ T) (hqS : ¬ q ∈ S) :
    N.act (swap p q) x = x := by
  have hpq : p ≠ q := fun e => hqS (e ▸ hpS)
  have hcL := fresh_not (p :: q :: (S ++ T))
  generalize sumL (p :: q :: (S ++ T)) + 1 = c at hcL
  have hpc : p ≠ c := fun e => hcL (e ▸ .head _)
  have hqc : q ≠ c := fun e => hcL (e ▸ .tail _ (.head _))
  have hcS : ¬ c ∈ S := fun m => hcL (.tail _ (.tail _ (Prp.mem_app_l m)))
  have hcT : ¬ c ∈ T := fun m => hcL (.tail _ (.tail _ (Prp.mem_app_r S m)))
  have e1 : N.act (swap p q) x = N.act (comp (swap p c) (comp (swap q c) (swap p c))) x :=
    N.resp _ _ (fun y => three_swaps p q c hpq hpc hqc y) x
  rw [e1, hc, hc, hT p c hpT hcT, hS q c hqS hcS, hT p c hpT hcT]

theorem swap_inter (N : NSet) (hc : ActComp N) (S T : List Nat) (x : N.X)
    (hS : SwapSupp N S x) (hT : SwapSupp N T x) : SwapSupp N (inter T S) x := by
  intro a b ha hb
  cases haS : memb a S with
  | false =>
    cases hbS : memb b S with
    | false => exact hS a b (memb_false _ _ haS) (memb_false _ _ hbS)
    | true =>
      have hbT : ¬ b ∈ T := fun m => hb (mem_inter T m S (memb_true _ _ hbS))
      cases haT : memb a T with
      | false => exact hT a b (memb_false _ _ haT) hbT
      | true =>
        rw [N.resp _ (swap b a) (fun y => swap_comm a b y) x]
        exact mixed N hc S T x hS hT b a (memb_true _ _ hbS) hbT (memb_false _ _ haS)
  | true =>
    have haT : ¬ a ∈ T := fun m => ha (mem_inter T m S (memb_true _ _ haS))
    cases hbT : memb b T with
    | false => exact hT a b haT (memb_false _ _ hbT)
    | true =>
      cases hbS : memb b S with
      | true => exact absurd (mem_inter T (memb_true _ _ hbT) S (memb_true _ _ hbS)) hb
      | false => exact mixed N hc S T x hS hT a b (memb_true _ _ haS) haT (memb_false _ _ hbS)

/-- gluing: X_S ∩ X_T ⊆ X_{S∩T} (and ⊇ by monotonicity) -/
theorem glue_inter (N : NSet) (hc : ActComp N) (S T : List Nat) (x : N.X)
    (hS : Supports N S x) (hT : Supports N T x) : SwapSupp N (inter T S) x :=
  swap_inter N hc S T x (perm_to_swap N S x hS) (perm_to_swap N T x hT)

theorem inter_sub (T : List Nat) {a : Nat} : (S : List Nat) → a ∈ inter T S → a ∈ S ∧ a ∈ T
  | [], m => nomatch m
  | b :: S, m => by
    unfold inter at m
    cases e : memb b T with
    | true =>
      rw [e] at m
      cases m with
      | head => exact ⟨.head _, memb_true _ _ e⟩
      | tail _ m' => exact (fun h => ⟨.tail _ h.1, h.2⟩) (inter_sub T S m')
    | false =>
      rw [e] at m
      exact (fun h => ⟨.tail _ h.1, h.2⟩) (inter_sub T S m)

/-- monotonicity: a swap-support of x inside S ∩ T is one of S and of T -/
theorem swap_mono (N : NSet) (S T : List Nat) (x : N.X) (h : SwapSupp N (inter T S) x) :
    SwapSupp N S x ∧ SwapSupp N T x :=
  ⟨fun a b ha hb => h a b (fun m => ha (inter_sub T S m).1) (fun m => hb (inter_sub T S m).1),
   fun a b ha hb => h a b (fun m => ha (inter_sub T S m).2) (fun m => hb (inter_sub T S m).2)⟩

end Nom

end Found

#print axioms Found.Nom.swf_invol
#print axioms Found.Nom.perm_to_swap
#print axioms Found.Nom.three_swaps
#print axioms Found.Nom.mixed
#print axioms Found.Nom.swap_inter
#print axioms Found.Nom.glue_inter
#print axioms Found.Nom.swap_mono
#print axioms Found.Nom.beq_true
#print axioms Found.Nom.beq_false
#print axioms Found.Nom.beq_refl
#print axioms Found.Nom.swf_a
#print axioms Found.Nom.swf_b
#print axioms Found.Nom.swf_other
#print axioms Found.Nom.memb_true
#print axioms Found.Nom.memb_false
#print axioms Found.Nom.mem_inter
#print axioms Found.Nom.le_sumL
#print axioms Found.Nom.fresh_not
#print axioms Found.Nom.swap_comm
#print axioms Found.Nom.inter_sub
