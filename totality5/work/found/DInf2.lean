/-
  T116, Scott's D∞, part 2. found/DInf2 — transfer maps between all levels
  of the tower (found/DInf1): Θ n m = (θ_{n,m}, θ'_{n,m}) with
  θ_{n,0} = p-iterate, θ'_{n,0} = e-iterate, θ_{n+1,m+1} f = θ_{n,m} ∘ f ∘ θ'_{n,m}
  (and the reverse), by structural recursion on n.  Compatibility with the
  projections and embeddings:  p_m (θ_{n,m+1} x) ≈ θ_{n,m} x  and
  θ'_{n,m+1} (e_m y) ≈ θ'_{n,m} y;  θ_{n,n} ≈ id ≈ θ'_{n,n}.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.DInf1

namespace Found

namespace DI

def up0 : (m : Nat) → CMap (D 0) (D m)
  | 0 => cid _
  | m + 1 => ccomp (e m) (up0 m)

def dn0 : (m : Nat) → CMap (D m) (D 0)
  | 0 => cid _
  | m + 1 => ccomp (dn0 m) (p m)

def Θ : (n m : Nat) → CMap (D n) (D m) × CMap (D m) (D n)
  | 0, m => (up0 m, dn0 m)
  | n + 1, 0 => (ccomp (Θ n 0).1 (p n), ccomp (e n) (Θ n 0).2)
  | n + 1, m + 1 => (conj (Θ n m).1 (Θ n m).2, conj (Θ n m).2 (Θ n m).1)

def th (n m : Nat) : CMap (D n) (D m) := (Θ n m).1
def ht (n m : Nat) : CMap (D m) (D n) := (Θ n m).2

theorem eqv_map {A B : CPO} (g : CMap A B) {a b : A.D} (h : Eqv A a b) : Eqv B (g.f a) (g.f b) :=
  ⟨g.mono h.1, g.mono h.2⟩

theorem eqv_fn {A B : CPO} {f g : CMap A B} (h : ∀ x, Eqv B (f.f x) (g.f x)) : Eqv (fn A B) f g :=
  ⟨fun x => (h x).1, fun x => (h x).2⟩

/-- the projection to level n is the evaluation at the embedded bottom, below level 0 -/
theorem lemG : (n : Nat) → ∀ x : (D (n + 1)).D,
    Eqv (D 0) ((th n 0).f ((p n).f x)) ((th n 0).f (x.f ((ht n 0).f False)))
  | 0, _ => eqv_refl _ _
  | n + 1, x => lemG n (ccomp (p n) (ccomp x (e n)))

/-- embeddings of embedded points of level 0 are constant maps -/
theorem lemH : (n : Nat) → ∀ z : (D 0).D,
    Eqv (D (n + 1)) ((e n).f ((ht n 0).f z)) (cconst (D n) ((ht n 0).f z))
  | 0, _ => eqv_refl _ _
  | n + 1, z => eqv_fn (fun y => eqv_map (e n) (⟨(lemH n z).1 _, (lemH n z).2 _⟩ :
      Eqv (D n) (((e n).f ((ht n 0).f z)).f ((p n).f y)) ((ht n 0).f z)))

/-- compatibility of the transfer maps with p and e -/
theorem compat : (n : Nat) → ∀ m,
    (∀ x : (D n).D, Eqv (D m) ((p m).f ((th n (m + 1)).f x)) ((th n m).f x)) ∧
    (∀ y : (D m).D, Eqv (D n) ((ht n (m + 1)).f ((e m).f y)) ((ht n m).f y))
  | 0, m => ⟨fun _ => pe m _, fun y => eqv_map (dn0 m) (pe m y)⟩
  | n + 1, 0 => ⟨fun x => eqv_symm _ (lemG n x), fun y => eqv_symm _ (lemH n y)⟩
  | n + 1, m + 1 =>
    ⟨fun x => eqv_fn (fun y => eqv_trans _ ((compat n m).1 _)
        (eqv_map (th n m) (eqv_map x ((compat n m).2 y)))),
     fun y => eqv_fn (fun z => eqv_trans _ ((compat n m).2 _)
        (eqv_map (ht n m) (eqv_map y ((compat n m).1 z))))⟩

/-- θ_{n,n} ≈ id ≈ θ'_{n,n} -/
theorem ident : (n : Nat) → (∀ x, Eqv (D n) ((th n n).f x) x) ∧ (∀ x, Eqv (D n) ((ht n n).f x) x)
  | 0 => ⟨fun x => eqv_refl _ x, fun x => eqv_refl _ x⟩
  | n + 1 => ⟨fun f => eqv_fn (fun y => eqv_trans _ ((ident n).1 _) (eqv_map f ((ident n).2 y))),
              fun f => eqv_fn (fun y => eqv_trans _ ((ident n).2 _) (eqv_map f ((ident n).1 y)))⟩

theorem th0 : (n : Nat) → th n 0 = dn0 n
  | 0 => rfl
  | n + 1 => congrArg (fun g => ccomp g (p n)) (th0 n)

theorem ht0 : (n : Nat) → ht n 0 = up0 n
  | 0 => rfl
  | n + 1 => congrArg (fun g => ccomp (e n) g) (ht0 n)

/-- moving the source up by e_n does not change the transfer -/
theorem src_up : (n : Nat) → ∀ m,
    (∀ x, Eqv (D m) ((th (n + 1) m).f ((e n).f x)) ((th n m).f x)) ∧
    (∀ u, Eqv (D n) ((p n).f ((ht (n + 1) m).f u)) ((ht n m).f u))
  | 0, 0 => ⟨fun x => pe 0 x, fun u => pe 0 u⟩
  | 0, m + 1 => ⟨fun x => by
        have h := lemH m x
        rw [ht0] at h
        exact eqv_fn (fun _ => ⟨(h.2 _), (h.1 _)⟩),
      fun u => by
        have h := lemG m u
        rw [th0, ht0] at h
        exact eqv_symm _ h⟩
  | n + 1, 0 => ⟨fun x => eqv_map (th (n + 1) 0) (pe (n + 1) x), fun u => pe (n + 1) _⟩
  | n + 1, m + 1 =>
    ⟨fun x => eqv_fn (fun u => eqv_trans _ ((src_up n m).1 _)
        (eqv_map (th n m) (eqv_map x ((src_up n m).2 u)))),
     fun u => eqv_fn (fun w => eqv_trans _ ((src_up n m).2 _)
        (eqv_map (ht n m) (eqv_map u ((src_up n m).1 w))))⟩

/-- upward: below the target, θ_{n,m+1} = e_m ∘ θ_{n,m} -/
theorem upw : (n : Nat) → ∀ m, n ≤ m →
    (∀ x, Eqv (D (m + 1)) ((th n (m + 1)).f x) ((e m).f ((th n m).f x))) ∧
    (∀ v, Eqv (D n) ((ht n (m + 1)).f v) ((ht n m).f ((p m).f v)))
  | 0, _, _ => ⟨fun _ => eqv_refl _ _, fun _ => eqv_refl _ _⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m + 1, h =>
    have ih := upw n m (Nat.le_of_succ_le_succ h)
    ⟨fun x => eqv_fn (fun u => eqv_trans _ (ih.1 _) (eqv_map (e m) (eqv_map (th n m) (eqv_map x (ih.2 u))))),
     fun v => eqv_fn (fun w => eqv_trans _ (ih.2 _) (eqv_map (ht n m) (eqv_map (p m) (eqv_map v (ih.1 w)))))⟩

/-- downward: above the target, θ_{n+1,m} = θ_{n,m} ∘ p_n -/
theorem dnw : (m : Nat) → ∀ n, m ≤ n →
    (∀ y, Eqv (D m) ((th (n + 1) m).f y) ((th n m).f ((p n).f y))) ∧
    (∀ v, Eqv (D (n + 1)) ((ht (n + 1) m).f v) ((e n).f ((ht n m).f v)))
  | 0, _, _ => ⟨fun _ => eqv_refl _ _, fun _ => eqv_refl _ _⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, n + 1, h =>
    have ih := dnw m n (Nat.le_of_succ_le_succ h)
    ⟨fun y => eqv_fn (fun u => eqv_trans _ (ih.1 _) (eqv_map (th n m) (eqv_map (p n) (eqv_map y (ih.2 u))))),
     fun v => eqv_fn (fun w => eqv_trans _ (ih.2 _) (eqv_map (e n) (eqv_map (ht n m) (eqv_map v (ih.1 w)))))⟩

/-! ## the inverse limit -/

def Compat (z : (n : Nat) → (D n).D) : Prop := ∀ n, Eqv (D n) ((p n).f (z (n + 1))) (z n)

theorem pbot : (n : Nat) → Eqv (D n) ((p n).f (D (n + 1)).bot) (D n).bot
  | 0 => eqv_refl _ _
  | n + 1 => eqv_fn (fun _ => pbot n)

theorem sup_eqv (A : CPO) (c d : Nat → A.D) (hc : Chain A c) (hd : Chain A d) (h : ∀ n, Eqv A (c n) (d n)) :
    Eqv A (A.sup c hc) (A.sup d hd) :=
  ⟨sup_mono A c d hc hd (fun n => (h n).1), sup_mono A d c hd hc (fun n => (h n).2)⟩

def Dinf : CPO.{0} where
  D := {z : (n : Nat) → (D n).D // Compat z}
  le z w := ∀ n, (D n).le (z.val n) (w.val n)
  le_refl _ _ := (D _).le_refl _
  le_trans h1 h2 n := (D n).le_trans (h1 n) (h2 n)
  bot := ⟨fun n => (D n).bot, pbot⟩
  bot_le _ n := (D n).bot_le _
  sup c hc := ⟨fun n => (D n).sup (fun k => (c k).val n) (fun k => hc k n), fun n =>
    eqv_trans _ (cmap_sup (p n) _ (fun k => hc k (n + 1)))
      (sup_eqv _ _ _ _ _ (fun k => (c k).property n))⟩
  sup_ub c hc k n := (D n).sup_ub (fun k => (c k).val n) (fun k => hc k n) k
  sup_least _ _ _ h n := (D n).sup_least _ _ _ (fun k => h k n)

/-- the embedding of level n into D∞ -/
def iota (n : Nat) (x : (D n).D) : Dinf.D := ⟨fun m => (th n m).f x, fun m => (compat n m).1 x⟩

theorem iota_mono (n : Nat) {x y : (D n).D} (h : (D n).le x y) : Dinf.le (iota n x) (iota n y) :=
  fun m => (th n m).mono h

theorem pi_iota (n : Nat) (x : (D n).D) : Eqv (D n) ((iota n x).val n) x := (ident n).1 x

theorem total : (a b : Nat) → a ≤ b ∨ b ≤ a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 => (total a b).elim (fun h => Or.inl (Nat.succ_le_succ h)) (fun h => Or.inr (Nat.succ_le_succ h))

theorem ep_compat (z : Dinf.D) (m : Nat) : (D (m + 1)).le ((e m).f (z.val m)) (z.val (m + 1)) :=
  (D (m + 1)).le_trans ((e m).mono (z.property m).2) (ep_le m _)

theorem down_eq (z : Dinf.D) (m : Nat) : ∀ n, m ≤ n → Eqv (D m) ((th n m).f (z.val n)) (z.val m) := by
  intro n h
  induction h with
  | refl => exact (ident m).1 _
  | step h' ih => exact eqv_trans _ ((dnw m _ h').1 _) (eqv_trans _ (eqv_map (th _ m) (z.property _)) ih)

theorem up_le (z : Dinf.D) (n : Nat) : ∀ m, n ≤ m → (D m).le ((th n m).f (z.val n)) (z.val m) := by
  intro m h
  induction h with
  | refl => exact ((ident n).1 _).1
  | step h' ih => exact (D _).le_trans ((upw n _ h').1 _).1 ((D _).le_trans ((e _).mono ih) (ep_compat z _))

/-- ι_n ∘ π_n ≤ id -/
theorem iota_pi (z : Dinf.D) (n : Nat) : Dinf.le (iota n (z.val n)) z := fun m =>
  (total m n).elim (fun h => (down_eq z m n h).1) (fun h => up_le z n m h)

/-- ι_n ∘ π_n increases with n -/
theorem iota_chain (z : Dinf.D) : Chain Dinf (fun n => iota n (z.val n)) := fun n m =>
  (D m).le_trans ((src_up n m).1 _).2 ((th (n + 1) m).mono (ep_compat z n))

/-- ⊔ ι_n ∘ π_n = id -/
theorem sup_iota (z : Dinf.D) : Eqv Dinf (Dinf.sup (fun n => iota n (z.val n)) (iota_chain z)) z :=
  ⟨Dinf.sup_least _ _ _ (fun n => iota_pi z n),
   fun m => (D m).le_trans ((ident m).1 _).2 (Dinf.sup_ub _ (iota_chain z) m m)⟩

end DI

end Found

#print axioms Found.DI.lemG
#print axioms Found.DI.lemH
#print axioms Found.DI.compat
#print axioms Found.DI.ident
#print axioms Found.DI.src_up
#print axioms Found.DI.upw
#print axioms Found.DI.dnw
#print axioms Found.DI.Dinf
#print axioms Found.DI.iota_pi
#print axioms Found.DI.iota_chain
#print axioms Found.DI.sup_iota
#print axioms Found.DI.eqv_map
#print axioms Found.DI.eqv_fn
#print axioms Found.DI.th0
#print axioms Found.DI.ht0
#print axioms Found.DI.pbot
#print axioms Found.DI.sup_eqv
#print axioms Found.DI.iota_mono
#print axioms Found.DI.pi_iota
#print axioms Found.DI.total
#print axioms Found.DI.ep_compat
#print axioms Found.DI.down_eq
#print axioms Found.DI.up_le
