/-
  lib/acc/AccDiscrim.lean — T46 shared library, P vs NP cell 5' (round 35b, wall W6): the discriminator lemma in
  counting form. If F is the threshold [#{i : f_i x} ≥ θ] of t Boolean functions on every point of a list X (a list
  with repetitions is any rational distribution), with A_f / B_f the number of points of X where f holds and F is
  true / false, then
      Σ_f A_f + θ · P0 ≥ θ · P1 + Σ_f B_f + P0        (disc_sum, P1 / P0 = #points with F true / false)
  and, when F is balanced on X (P1 = P0 = P), some f_i has advantage t · A_f ≥ t · B_f + P (disc_exists, found by a
  finite search). With the split c_j = Σ_v [c_j ≥ v] of a sum protocol into (k+1)·S cylinder functions this is the
  Hastad–Goldmann step "threshold sum protocol ⇒ a cylinder with correlation ≥ 1/((k+1)S)".
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNofCube

namespace LibAccDiscrim

variable {α : Type}

def sumX (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: X => w x + sumX w X

theorem sumX_add (w v : α → Nat) : ∀ X : List α, sumX (fun x => w x + v x) X = sumX w X + sumX v X
  | [] => rfl
  | x :: X => by
    show w x + v x + sumX (fun x => w x + v x) X = w x + sumX w X + (v x + sumX v X)
    rw [sumX_add w v X]
    generalize w x = a; generalize v x = b; generalize sumX w X = c; generalize sumX v X = d; lib_nat

theorem sumX_congr (w v : α → Nat) : ∀ X : List α, (∀ x, w x = v x) → sumX w X = sumX v X
  | [], _ => rfl
  | x :: X, h => by
    show w x + sumX w X = v x + sumX v X
    rw [h x, sumX_congr w v X h]

theorem sumX_le (w v : α → Nat) : ∀ X : List α, (∀ x, w x ≤ v x) → sumX w X ≤ sumX v X
  | [], _ => Nat.le_refl 0
  | x :: X, h => Nat.add_le_add (h x) (sumX_le w v X h)

theorem sumX_zero : ∀ X : List α, sumX (fun _ => 0) X = 0
  | [] => rfl
  | _ :: X => by show 0 + sumX (fun _ => 0) X = 0; rw [sumX_zero X]

theorem sumX_mul (c : Nat) (w : α → Nat) : ∀ X : List α, sumX (fun x => c * w x) X = c * sumX w X
  | [] => (Nat.mul_zero c).symm
  | x :: X => by
    show c * w x + sumX (fun x => c * w x) X = c * (w x + sumX w X)
    rw [sumX_mul c w X, Nat.left_distrib]

/-- number of true functions at x. -/
def cntF (x : α) : List (α → Bool) → Nat
  | [] => 0
  | f :: fs => cond (f x) 1 0 + cntF x fs

/-- sum over the functions. -/
def sumL (a : (α → Bool) → Nat) : List (α → Bool) → Nat
  | [] => 0
  | f :: fs => a f + sumL a fs

def Acnt (F : α → Bool) (X : List α) (f : α → Bool) : Nat := sumX (fun x => cond (F x && f x) 1 0) X
def Bcnt (F : α → Bool) (X : List α) (f : α → Bool) : Nat := sumX (fun x => cond (!(F x) && f x) 1 0) X

/-- double counting. -/
theorem dc_A (F : α → Bool) (X : List α) : ∀ fs : List (α → Bool),
    sumL (Acnt F X) fs = sumX (fun x => cond (F x) (cntF x fs) 0) X
  | [] => ((sumX_congr _ (fun _ => 0) X (fun x => by cases F x <;> rfl)).trans (sumX_zero X)).symm
  | f :: fs => by
    show Acnt F X f + sumL (Acnt F X) fs = _
    rw [dc_A F X fs]; unfold Acnt; rw [← sumX_add]
    exact sumX_congr _ _ X (fun x => by
      show cond (F x && f x) 1 0 + cond (F x) (cntF x fs) 0 = cond (F x) (cond (f x) 1 0 + cntF x fs) 0
      cases F x <;> cases f x <;> rfl)

theorem dc_B (F : α → Bool) (X : List α) : ∀ fs : List (α → Bool),
    sumL (Bcnt F X) fs = sumX (fun x => cond (F x) 0 (cntF x fs)) X
  | [] => ((sumX_congr _ (fun _ => 0) X (fun x => by cases F x <;> rfl)).trans (sumX_zero X)).symm
  | f :: fs => by
    show Bcnt F X f + sumL (Bcnt F X) fs = _
    rw [dc_B F X fs]; unfold Bcnt; rw [← sumX_add]
    exact sumX_congr _ _ X (fun x => by
      show cond (!(F x) && f x) 1 0 + cond (F x) 0 (cntF x fs) = cond (F x) 0 (cond (f x) 1 0 + cntF x fs)
      cases F x <;> cases f x <;> rfl)

def P1 (F : α → Bool) (X : List α) : Nat := sumX (fun x => cond (F x) 1 0) X
def P0 (F : α → Bool) (X : List α) : Nat := sumX (fun x => cond (F x) 0 1) X

/-- F is the threshold of fs at θ on X. -/
def Thr (F : α → Bool) (fs : List (α → Bool)) (θ : Nat) (X : List α) : Prop :=
  ∀ x, x ∈ X → (F x = true → θ ≤ cntF x fs) ∧ (F x = false → cntF x fs + 1 ≤ θ)

theorem thr_tail {F : α → Bool} {fs : List (α → Bool)} {θ : Nat} {x : α} {X : List α} (h : Thr F fs θ (x :: X)) :
    Thr F fs θ X := fun y hy => h y (List.Mem.tail x hy)

theorem lowA (F : α → Bool) (fs : List (α → Bool)) (θ : Nat) : ∀ X : List α, Thr F fs θ X →
    θ * P1 F X ≤ sumX (fun x => cond (F x) (cntF x fs) 0) X
  | [], _ => Nat.le_of_eq (Nat.mul_zero θ)
  | x :: X, h => by
    show θ * (cond (F x) 1 0 + P1 F X) ≤ cond (F x) (cntF x fs) 0 + sumX (fun x => cond (F x) (cntF x fs) 0) X
    rw [Nat.left_distrib]
    refine Nat.add_le_add ?_ (lowA F fs θ X (thr_tail h))
    have hx := h x (List.Mem.head X)
    cases e : F x with
    | false => exact Nat.le_of_eq (Nat.mul_zero θ)
    | true => exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one θ)) (hx.1 e)

theorem upB (F : α → Bool) (fs : List (α → Bool)) (θ : Nat) : ∀ X : List α, Thr F fs θ X →
    sumX (fun x => cond (F x) 0 (cntF x fs)) X + P0 F X ≤ θ * P0 F X
  | [], _ => Nat.le_refl 0
  | x :: X, h => by
    show cond (F x) 0 (cntF x fs) + sumX (fun x => cond (F x) 0 (cntF x fs)) X + (cond (F x) 0 1 + P0 F X) ≤
      θ * (cond (F x) 0 1 + P0 F X)
    rw [Nat.left_distrib]
    have ih := upB F fs θ X (thr_tail h)
    have hx := h x (List.Mem.head X)
    have hx' : cond (F x) 0 (cntF x fs) + cond (F x) 0 1 ≤ θ * cond (F x) 0 1 := by
      cases e : F x with
      | true => exact Nat.le_refl 0
      | false => exact Nat.le_trans (hx.2 e) (Nat.le_of_eq (Nat.mul_one θ).symm)
    have := Nat.add_le_add hx' ih
    generalize cond (F x) 0 (cntF x fs) = a at this ⊢
    generalize cond (F x) 0 1 = b at this ⊢
    generalize sumX (fun x => cond (F x) 0 (cntF x fs)) X = c at this ⊢
    generalize P0 F X = d at this ⊢
    exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) this

/-- **Discriminator sum.** -/
theorem disc_sum (F : α → Bool) (fs : List (α → Bool)) (θ : Nat) (X : List α) (h : Thr F fs θ X) :
    θ * P1 F X + sumL (Bcnt F X) fs + P0 F X ≤ sumL (Acnt F X) fs + θ * P0 F X := by
  rw [dc_A, dc_B]
  have a := lowA F fs θ X h
  have b := upB F fs θ X h
  generalize sumX (fun x => cond (F x) (cntF x fs) 0) X = A at a ⊢
  generalize sumX (fun x => cond (F x) 0 (cntF x fs)) X = B at b ⊢
  have := Nat.add_le_add a b
  exact Nat.le_trans (Nat.le_of_eq (by generalize θ * P1 F X = u; generalize P0 F X = v; lib_nat))
    (Nat.le_trans this (Nat.le_of_eq (by generalize θ * P0 F X = u; lib_nat)))

theorem sumL_lt (a b : (α → Bool) → Nat) (P : Nat) : ∀ fs : List (α → Bool),
    (∀ f, f ∈ fs → a f < b f + P) → sumL a fs + fs.length ≤ sumL b fs + fs.length * P
  | [], _ => by show 0 + 0 ≤ 0 + 0 * P; rw [Nat.zero_mul]; exact Nat.le_refl _
  | f :: fs, h => by
    have ih := sumL_lt a b P fs (fun g hg => h g (List.Mem.tail f hg))
    have hf := h f (List.Mem.head fs)
    show a f + sumL a fs + (fs.length + 1) ≤ b f + sumL b fs + (fs.length + 1) * P
    rw [Nat.succ_mul]
    have := Nat.add_le_add hf ih
    generalize a f = p at this ⊢; generalize sumL a fs = q at this ⊢
    generalize b f = r at this ⊢; generalize sumL b fs = s at this ⊢
    generalize fs.length * P = m at this ⊢; generalize fs.length = n at this ⊢
    exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans this (Nat.le_of_eq (by lib_nat)))

theorem sumL_mul (c : Nat) (a : (α → Bool) → Nat) : ∀ fs : List (α → Bool), sumL (fun f => c * a f) fs = c * sumL a fs
  | [] => (Nat.mul_zero c).symm
  | f :: fs => by
    show c * a f + sumL (fun f => c * a f) fs = c * (a f + sumL a fs)
    rw [sumL_mul c a fs, Nat.left_distrib]

/-- finite search: either some f has the advantage or none has. -/
theorem search (p : (α → Bool) → Nat) (q : (α → Bool) → Nat) : ∀ fs : List (α → Bool),
    (∃ f, f ∈ fs ∧ q f ≤ p f) ∨ (∀ f, f ∈ fs → p f < q f)
  | [] => Or.inr (fun _ h => nomatch h)
  | f :: fs =>
    match Nat.lt_or_ge (p f) (q f) with
    | Or.inr hge => Or.inl ⟨f, List.Mem.head fs, hge⟩
    | Or.inl hlt =>
      match search p q fs with
      | Or.inl ⟨g, hg, h⟩ => Or.inl ⟨g, List.Mem.tail f hg, h⟩
      | Or.inr hall => Or.inr (fun g hg => match hg with
        | List.Mem.head _ => hlt
        | List.Mem.tail _ hm => hall g hm)

theorem cancel_l : ∀ u x y : Nat, u + x ≤ u + y → x ≤ y
  | 0, x, y, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | u + 1, x, y, h => cancel_l u x y (Nat.le_of_succ_le_succ (by rw [Nat.succ_add, Nat.succ_add] at h; exact h))

theorem fin_contra (A B : (α → Bool) → Nat) (P : Nat) (hP : 1 ≤ P) : ∀ fs : List (α → Bool),
    fs.length * sumL A fs + fs.length ≤ fs.length * sumL B fs + fs.length * P →
    fs.length * sumL B fs + fs.length * P ≤ fs.length * sumL A fs → sumL B fs + P ≤ sumL A fs → False
  | [], _, _, d' => Nat.not_succ_le_zero 0 (Nat.le_trans hP (Nat.le_trans (Nat.le_add_left P 0) d'))
  | _ :: gs, s, d2, _ => Nat.not_succ_le_self _
      (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le gs.length)) _) (Nat.le_trans s d2))

/-- **Discriminator lemma (balanced form)**: if F is the threshold of the t functions fs on X and F is balanced on X
    (P ≥ 1 points of each value), some f in fs has t · A_f ≥ t · B_f + P. -/
theorem disc_exists (F : α → Bool) (fs : List (α → Bool)) (θ : Nat) (X : List α) (h : Thr F fs θ X)
    (P : Nat) (hP : 1 ≤ P) (h1 : P1 F X = P) (h0 : P0 F X = P) :
    ∃ f, f ∈ fs ∧ fs.length * Bcnt F X f + P ≤ fs.length * Acnt F X f := by
  have d := disc_sum F fs θ X h
  rw [h1, h0] at d
  have d' : sumL (Bcnt F X) fs + P ≤ sumL (Acnt F X) fs := by
    generalize sumL (Bcnt F X) fs = b at d ⊢; generalize sumL (Acnt F X) fs = a at d ⊢
    generalize θ * P = u at d
    have e1 : u + (b + P) = u + b + P := by lib_nat
    have e2 : a + u = u + a := by lib_nat
    exact cancel_l _ _ _ (Nat.le_trans (Nat.le_of_eq e1) (Nat.le_trans d (Nat.le_of_eq e2)))
  match search (fun f => fs.length * Acnt F X f) (fun f => fs.length * Bcnt F X f + P) fs with
  | Or.inl r => exact r
  | Or.inr hall =>
    have s := sumL_lt (fun f => fs.length * Acnt F X f) (fun f => fs.length * Bcnt F X f) P fs hall
    rw [sumL_mul, sumL_mul] at s
    have d2 := Nat.mul_le_mul_left fs.length d'
    rw [Nat.left_distrib] at d2
    exact (fin_contra (Acnt F X) (Bcnt F X) P hP fs s d2 d').elim

end LibAccDiscrim

#print axioms LibAccDiscrim.sumX_add
#print axioms LibAccDiscrim.sumX_congr
#print axioms LibAccDiscrim.sumX_le
#print axioms LibAccDiscrim.sumX_zero
#print axioms LibAccDiscrim.sumX_mul
#print axioms LibAccDiscrim.dc_A
#print axioms LibAccDiscrim.dc_B
#print axioms LibAccDiscrim.thr_tail
#print axioms LibAccDiscrim.lowA
#print axioms LibAccDiscrim.upB
#print axioms LibAccDiscrim.disc_sum
#print axioms LibAccDiscrim.sumL_lt
#print axioms LibAccDiscrim.sumL_mul
#print axioms LibAccDiscrim.search
#print axioms LibAccDiscrim.cancel_l
#print axioms LibAccDiscrim.fin_contra
#print axioms LibAccDiscrim.disc_exists
