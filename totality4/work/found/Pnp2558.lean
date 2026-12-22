/-
  T330 piece 2558. found/Pnp2558 -- W59, steps P2-P3: the group-ring product, read through characters.
  For columns g j (vectors Nat -> Nat) and coefficients a j, put P n c = prod_{j<n} (a j - chi_c(g j)) mod 7
  (written a j + 6 chi_c(g j)) and F n h by F 0 h = [h = 0], F (n+1) h = a n F n h + 6 F n (h + g n). Then
  sum_c P n c chi_c(h) = 6^t F n h mod 7 (key). F n h vanishes mod 7 when no subsequence sum of g 0 .. g (n-1)
  reaches -h (vanish); if no nonempty subsequence sums to 0 mod 6 (ZSF), F n 0 = prod_{j<n} a j mod 7 (f_zero).
  Hence (kill; Alford-Granville-Pomerance 1994, Theorem 1.1, the coefficient of the identity): if every a j is a
  nonzero residue mod 7 and every character c has some j < n with a j = chi_c(g j) mod 7, the sequence is not
  zero-sum free.
    * P, vadd, F, sumL_eq, sumL_add, stepId, key, zz01, zz_congr, zz_zero, ss, ext, blt_self, blt_lt, ss_congr,
      ss_ext0, ss_ext1, Reach, vanish, ZSF, zsf_le, prodA, f_zero, le7, nzr, nz_mul, nz_pow6, nz_prod, le_cases,
      prod_zero, sumL_zero, kill.
  CIC dependence: none.
-/
import found.Pnp2557
namespace Found.Pnp2558
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2557 (E e_refl e_symm e_trans e_add e_mul om dot sh dot_add sumL sumL_mul allC zz orth p7 p6 om_add)

def P (g : Nat -> Nat -> Nat) (a : Nat -> Nat) : Nat -> List Nat -> Nat
  | 0, _ => 1
  | n + 1, c => P g a n c * (a n + 6 * om (dot c (g n)))

def vadd (h k : Nat -> Nat) (i : Nat) : Nat := h i + k i

def F (t : Nat) (g : Nat -> Nat -> Nat) (a : Nat -> Nat) : Nat -> (Nat -> Nat) -> Nat
  | 0, h => zz t h
  | n + 1, h => a n * F t g a n h + 6 * F t g a n (vadd h (g n))

theorem sumL_eq {A : Type} (f k : A -> Nat) (hk : forall x, f x = k x) : forall l : List A, sumL f l = sumL k l
  | [] => rfl
  | x :: l => by
    show f x + sumL f l = k x + sumL k l
    rw [hk x, sumL_eq f k hk l]

theorem sumL_add {A : Type} (f k : A -> Nat) : forall l : List A, sumL (fun x => f x + k x) l = sumL f l + sumL k l
  | [] => rfl
  | x :: l => by
    show f x + k x + sumL (fun x => f x + k x) l = f x + sumL f l + (k x + sumL k l)
    rw [sumL_add f k l]; lib_nat

theorem stepId (p x o1 o2 : Nat) : p * (x + 6 * o1) * o2 = x * (p * o2) + 6 * (p * (o1 * o2)) := by lib_nat

theorem fin_id (S F1 F2 x : Nat) : x * (S * F1) + 6 * (S * F2) = S * (x * F1 + 6 * F2) := by lib_nat

/-- **The product read through characters.** -/
theorem key (t : Nat) (g : Nat -> Nat -> Nat) (a : Nat -> Nat) : forall (n : Nat) (h : Nat -> Nat),
    E (sumL (fun c => P g a n c * om (dot c h)) (allC t)) (6 ^ t * F t g a n h)
  | 0, h => by
    rw [sumL_eq (fun c => P g a 0 c * om (dot c h)) (fun c => om (dot c h)) (fun _ => Nat.one_mul _)]
    exact orth t h
  | n + 1, h => by
    rw [sumL_eq (fun c => P g a (n + 1) c * om (dot c h))
      (fun c => a n * (P g a n c * om (dot c h)) + 6 * (P g a n c * (om (dot c (g n)) * om (dot c h))))
      (fun c => stepId (P g a n c) (a n) _ _), sumL_add, sumL_mul, sumL_mul]
    have h2 : E (sumL (fun c => P g a n c * (om (dot c (g n)) * om (dot c h))) (allC t))
        (sumL (fun c => P g a n c * om (dot c (vadd h (g n)))) (allC t)) :=
      Found.Pnp2557.sumL_congr _ _ (allC t) (fun c => e_mul (e_refl _) (by
        show E (om (dot c (g n)) * om (dot c h)) (om (dot c (fun i => h i + g n i)))
        rw [dot_add, Nat.mul_comm]
        exact e_symm (om_add _ _)))
    refine e_trans (e_add (e_mul (e_refl (a n)) (key t g a n h))
      (e_mul (e_refl 6) (e_trans h2 (key t g a n (vadd h (g n)))))) ?_
    show E (a n * (6 ^ t * F t g a n h) + 6 * (6 ^ t * F t g a n (vadd h (g n))))
      (6 ^ t * (a n * F t g a n h + 6 * F t g a n (vadd h (g n))))
    rw [fin_id]; exact e_refl _

theorem zz01 : forall (t : Nat) (h : Nat -> Nat), zz t h = 0 \/ zz t h = 1
  | 0, _ => Or.inr rfl
  | t + 1, h => by
    show cond (Nat.beq (md 6 (h 0)) 0) (zz t (sh h)) 0 = 0 \/ cond (Nat.beq (md 6 (h 0)) 0) (zz t (sh h)) 0 = 1
    cases Nat.beq (md 6 (h 0)) 0 with
    | true => exact zz01 t (sh h)
    | false => exact Or.inl rfl

theorem zz_congr : forall (t : Nat) (v w : Nat -> Nat), (forall i, v i = w i) -> zz t v = zz t w
  | 0, _, _, _ => rfl
  | t + 1, v, w, h => by
    show cond (Nat.beq (md 6 (v 0)) 0) (zz t (sh v)) 0 = cond (Nat.beq (md 6 (w 0)) 0) (zz t (sh w)) 0
    rw [h 0, zz_congr t (sh v) (sh w) (fun i => h (i + 1))]

theorem zz_zero : forall (t : Nat) (v : Nat -> Nat), (forall i, v i = 0) -> zz t v = 1
  | 0, _, _ => rfl
  | t + 1, v, h => by
    show cond (Nat.beq (md 6 (v 0)) 0) (zz t (sh v)) 0 = 1
    rw [h 0]
    exact zz_zero t (sh v) (fun i => h (i + 1))

/-- The subsequence sum selected by s among the first n columns. -/
def ss (g : Nat -> Nat -> Nat) (s : Nat -> Bool) : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, i => ss g s n i + cond (s n) (g n i) 0

/-- s below n, b from n on. -/
def ext (s : Nat -> Bool) (b : Bool) (n j : Nat) : Bool := cond (Nat.blt j n) (s j) b

theorem blt_self : forall n : Nat, Nat.blt n n = false
  | 0 => rfl
  | n + 1 => blt_self n

theorem blt_lt (j n : Nat) (h : j < n) : Nat.blt j n = true := Nat.ble_eq_true_of_le h

theorem ss_congr (g : Nat -> Nat -> Nat) (s s' : Nat -> Bool) : forall n : Nat, (forall j, j < n -> s j = s' j) ->
    forall i, ss g s n i = ss g s' n i
  | 0, _, _ => rfl
  | n + 1, h, i => by
    show ss g s n i + cond (s n) (g n i) 0 = ss g s' n i + cond (s' n) (g n i) 0
    rw [ss_congr g s s' n (fun j hj => h j (Nat.lt_succ_of_lt hj)) i, h n (Nat.lt_succ_self n)]

theorem ss_ext (g : Nat -> Nat -> Nat) (s : Nat -> Bool) (b : Bool) (n i : Nat) :
    ss g (ext s b n) (n + 1) i = ss g s n i + cond b (g n i) 0 := by
  show ss g (ext s b n) n i + cond (cond (Nat.blt n n) (s n) b) (g n i) 0 = _
  rw [blt_self, ss_congr g (ext s b n) s n (fun j hj => by
    show cond (Nat.blt j n) (s j) b = s j
    rw [blt_lt j n hj]; rfl) i]
  rfl

def Reach (t : Nat) (g : Nat -> Nat -> Nat) (n : Nat) (h : Nat -> Nat) : Prop :=
  exists s : Nat -> Bool, zz t (vadd h (ss g s n)) = 1

theorem vanish (t : Nat) (g : Nat -> Nat -> Nat) (a : Nat -> Nat) : forall (n : Nat) (h : Nat -> Nat),
    Not (Reach t g n h) -> E (F t g a n h) 0
  | 0, h, hr => by
    show E (zz t h) 0
    cases zz01 t h with
    | inl e => rw [e]; exact e_refl 0
    | inr e => exact absurd ⟨fun _ => false, by
        rw [zz_congr t (vadd h (ss g (fun _ => false) 0)) h (fun i => Nat.add_zero (h i))]; exact e⟩ hr
  | n + 1, h, hr => by
    have h1 : Not (Reach t g n h) := fun ⟨s, hs⟩ => hr ⟨ext s false n, by
      rw [zz_congr t (vadd h (ss g (ext s false n) (n + 1))) (vadd h (ss g s n)) (fun i => by
        show h i + ss g (ext s false n) (n + 1) i = h i + ss g s n i
        rw [ss_ext]; rfl)]
      exact hs⟩
    have h2 : Not (Reach t g n (vadd h (g n))) := fun ⟨s, hs⟩ => hr ⟨ext s true n, by
      rw [zz_congr t (vadd h (ss g (ext s true n) (n + 1))) (vadd (vadd h (g n)) (ss g s n)) (fun i => by
        show h i + ss g (ext s true n) (n + 1) i = h i + g n i + ss g s n i
        rw [ss_ext]; show h i + (ss g s n i + g n i) = h i + g n i + ss g s n i; lib_nat)]
      exact hs⟩
    refine e_trans (e_add (e_mul (e_refl (a n)) (vanish t g a n h h1))
      (e_mul (e_refl 6) (vanish t g a n (vadd h (g n)) h2))) ?_
    rw [Nat.mul_zero, Nat.mul_zero]; exact e_refl 0

/-- No nonempty subsequence of the first n columns sums to 0 mod 6 (on the first t coordinates). -/
def ZSF (t : Nat) (g : Nat -> Nat -> Nat) (n : Nat) : Prop :=
  forall s : Nat -> Bool, zz t (ss g s n) = 1 -> forall j, j < n -> s j = false

theorem zsf_le (t : Nat) (g : Nat -> Nat -> Nat) (n : Nat) (hz : ZSF t g (n + 1)) : ZSF t g n := fun s hs j hj => by
  have q := hz (ext s false n) (by
    rw [zz_congr t (ss g (ext s false n) (n + 1)) (ss g s n) (fun i => by rw [ss_ext]; rfl)]; exact hs)
    j (Nat.lt_succ_of_lt hj)
  have e : ext s false n j = s j := by show cond (Nat.blt j n) (s j) false = s j; rw [blt_lt j n hj]; rfl
  rw [e] at q; exact q

def prodA (a : Nat -> Nat) : Nat -> Nat
  | 0 => 1
  | n + 1 => prodA a n * a n

theorem f_zero (t : Nat) (g : Nat -> Nat -> Nat) (a : Nat -> Nat) : forall n : Nat, ZSF t g n ->
    E (F t g a n (fun _ => 0)) (prodA a n)
  | 0, _ => by show E (zz t (fun _ => 0)) 1; rw [zz_zero t _ (fun _ => rfl)]; exact e_refl 1
  | n + 1, hz => by
    have hr : Not (Reach t g n (vadd (fun _ => 0) (g n))) := fun ⟨s, hs⟩ => by
      have q := hz (ext s true n) (by
        rw [zz_congr t (ss g (ext s true n) (n + 1)) (vadd (vadd (fun _ => 0) (g n)) (ss g s n)) (fun i => by
          rw [ss_ext]; show ss g s n i + g n i = 0 + g n i + ss g s n i; lib_nat)]
        exact hs) n (Nat.lt_succ_self n)
      have e : ext s true n n = true := by show cond (Nat.blt n n) (s n) true = true; rw [blt_self]; rfl
      rw [e] at q; exact Bool.noConfusion q
    refine e_trans (e_add (e_mul (e_refl (a n)) (f_zero t g a n (zsf_le t g n hz)))
      (e_mul (e_refl 6) (vanish t g a n _ hr))) ?_
    show E (a n * prodA a n + 6 * 0) (prodA a n * a n)
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_comm]; exact e_refl _

theorem le7 (k : Nat) : Not (k + 7 < 7) := fun h =>
  Nat.not_succ_le_self 7 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 7 k)) h)

theorem nzr : forall r s : Nat, r < 7 -> s < 7 -> r ≠ 0 -> s ≠ 0 -> md 7 (r * s) ≠ 0
  | 0, _, _, _, h, _ => absurd rfl h
  | 1, 0, _, _, _, h => absurd rfl h
  | 1, 1, _, _, _, _ => fun e => nomatch (e : (1 : Nat) = 0)
  | 1, 2, _, _, _, _ => fun e => nomatch (e : (2 : Nat) = 0)
  | 1, 3, _, _, _, _ => fun e => nomatch (e : (3 : Nat) = 0)
  | 1, 4, _, _, _, _ => fun e => nomatch (e : (4 : Nat) = 0)
  | 1, 5, _, _, _, _ => fun e => nomatch (e : (5 : Nat) = 0)
  | 1, 6, _, _, _, _ => fun e => nomatch (e : (6 : Nat) = 0)
  | 1, _ + 7, _, h, _, _ => absurd h (le7 _)
  | 2, 0, _, _, _, h => absurd rfl h
  | 2, 1, _, _, _, _ => fun e => nomatch (e : (2 : Nat) = 0)
  | 2, 2, _, _, _, _ => fun e => nomatch (e : (4 : Nat) = 0)
  | 2, 3, _, _, _, _ => fun e => nomatch (e : (6 : Nat) = 0)
  | 2, 4, _, _, _, _ => fun e => nomatch (e : (1 : Nat) = 0)
  | 2, 5, _, _, _, _ => fun e => nomatch (e : (3 : Nat) = 0)
  | 2, 6, _, _, _, _ => fun e => nomatch (e : (5 : Nat) = 0)
  | 2, _ + 7, _, h, _, _ => absurd h (le7 _)
  | 3, 0, _, _, _, h => absurd rfl h
  | 3, 1, _, _, _, _ => fun e => nomatch (e : (3 : Nat) = 0)
  | 3, 2, _, _, _, _ => fun e => nomatch (e : (6 : Nat) = 0)
  | 3, 3, _, _, _, _ => fun e => nomatch (e : (2 : Nat) = 0)
  | 3, 4, _, _, _, _ => fun e => nomatch (e : (5 : Nat) = 0)
  | 3, 5, _, _, _, _ => fun e => nomatch (e : (1 : Nat) = 0)
  | 3, 6, _, _, _, _ => fun e => nomatch (e : (4 : Nat) = 0)
  | 3, _ + 7, _, h, _, _ => absurd h (le7 _)
  | 4, 0, _, _, _, h => absurd rfl h
  | 4, 1, _, _, _, _ => fun e => nomatch (e : (4 : Nat) = 0)
  | 4, 2, _, _, _, _ => fun e => nomatch (e : (1 : Nat) = 0)
  | 4, 3, _, _, _, _ => fun e => nomatch (e : (5 : Nat) = 0)
  | 4, 4, _, _, _, _ => fun e => nomatch (e : (2 : Nat) = 0)
  | 4, 5, _, _, _, _ => fun e => nomatch (e : (6 : Nat) = 0)
  | 4, 6, _, _, _, _ => fun e => nomatch (e : (3 : Nat) = 0)
  | 4, _ + 7, _, h, _, _ => absurd h (le7 _)
  | 5, 0, _, _, _, h => absurd rfl h
  | 5, 1, _, _, _, _ => fun e => nomatch (e : (5 : Nat) = 0)
  | 5, 2, _, _, _, _ => fun e => nomatch (e : (3 : Nat) = 0)
  | 5, 3, _, _, _, _ => fun e => nomatch (e : (1 : Nat) = 0)
  | 5, 4, _, _, _, _ => fun e => nomatch (e : (6 : Nat) = 0)
  | 5, 5, _, _, _, _ => fun e => nomatch (e : (4 : Nat) = 0)
  | 5, 6, _, _, _, _ => fun e => nomatch (e : (2 : Nat) = 0)
  | 5, _ + 7, _, h, _, _ => absurd h (le7 _)
  | 6, 0, _, _, _, h => absurd rfl h
  | 6, 1, _, _, _, _ => fun e => nomatch (e : (6 : Nat) = 0)
  | 6, 2, _, _, _, _ => fun e => nomatch (e : (5 : Nat) = 0)
  | 6, 3, _, _, _, _ => fun e => nomatch (e : (4 : Nat) = 0)
  | 6, 4, _, _, _, _ => fun e => nomatch (e : (3 : Nat) = 0)
  | 6, 5, _, _, _, _ => fun e => nomatch (e : (2 : Nat) = 0)
  | 6, 6, _, _, _, _ => fun e => nomatch (e : (1 : Nat) = 0)
  | 6, _ + 7, _, h, _, _ => absurd h (le7 _)
  | _ + 7, _, h, _, _, _ => absurd h (le7 _)

theorem nz_mul (x y : Nat) (hx : md 7 x ≠ 0) (hy : md 7 y ≠ 0) : md 7 (x * y) ≠ 0 := by
  rw [LibMod.md_mul p7]
  exact nzr _ _ (LibMod.md_lt p7 x) (LibMod.md_lt p7 y) hx hy

theorem nz_pow6 : forall t : Nat, md 7 (6 ^ t) ≠ 0
  | 0 => fun e => nomatch (e : (1 : Nat) = 0)
  | t + 1 => by rw [Nat.pow_succ]; exact nz_mul _ _ (nz_pow6 t) (fun e => nomatch (e : (6 : Nat) = 0))

theorem nz_prod (a : Nat -> Nat) (ha : forall j, md 7 (a j) ≠ 0) : forall n, md 7 (prodA a n) ≠ 0
  | 0 => fun e => nomatch (e : (1 : Nat) = 0)
  | n + 1 => nz_mul _ _ (nz_prod a ha n) (ha n)

theorem le_cases : forall j n : Nat, j ≤ n -> j = n \/ j < n
  | 0, 0, _ => Or.inl rfl
  | 0, _ + 1, _ => Or.inr (Nat.zero_lt_succ _)
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, n + 1, h => match le_cases j n (Nat.le_of_succ_le_succ h) with
    | Or.inl e => Or.inl (congrArg Nat.succ e)
    | Or.inr l => Or.inr (Nat.succ_lt_succ l)

theorem prod_zero (g : Nat -> Nat -> Nat) (a : Nat -> Nat) (c : List Nat) : forall n : Nat,
    (exists j, j < n /\ E (a j + 6 * om (dot c (g j))) 0) -> E (P g a n c) 0
  | 0, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | n + 1, ⟨j, hj, he⟩ => by
    show E (P g a n c * (a n + 6 * om (dot c (g n)))) 0
    cases le_cases j n (Nat.le_of_lt_succ hj) with
    | inl e =>
      rw [e] at he
      refine e_trans (e_mul (e_refl _) he) ?_
      rw [Nat.mul_zero]; exact e_refl 0
    | inr l =>
      refine e_trans (e_mul (prod_zero g a c n ⟨j, l, he⟩) (e_refl _)) ?_
      rw [Nat.zero_mul]; exact e_refl 0

theorem sumL_zero {A : Type} (f : A -> Nat) : forall L : List A, (forall c, List.Mem c L -> E (f c) 0) -> E (sumL f L) 0
  | [], _ => e_refl 0
  | c :: L, h => e_trans (e_add (h c (List.Mem.head _)) (sumL_zero f L (fun d hd => h d (List.Mem.tail _ hd)))) (e_refl 0)

/-- **Zero-sum freeness against killing coefficients** (AGP 1994, Theorem 1.1, mod 7 form). -/
theorem kill (t n : Nat) (g : Nat -> Nat -> Nat) (a : Nat -> Nat) (hz : ZSF t g n) (ha : forall j, md 7 (a j) ≠ 0)
    (hc : forall c, List.Mem c (allC t) -> exists j, j < n /\ E (a j + 6 * om (dot c (g j))) 0) : False := by
  have k1 := key t g a n (fun _ => 0)
  have k2 : E (sumL (fun c => P g a n c * om (dot c (fun _ => 0))) (allC t)) 0 :=
    sumL_zero _ (allC t) (fun c hc' => e_trans (e_mul (prod_zero g a c n (hc c hc')) (e_refl _)) (by
      rw [Nat.zero_mul]; exact e_refl 0))
  have k3 : E 0 (6 ^ t * prodA a n) :=
    e_trans (e_symm k2) (e_trans k1 (e_mul (e_refl _) (f_zero t g a n hz)))
  exact nz_mul _ _ (nz_pow6 t) (nz_prod a ha n) k3.symm

end Found.Pnp2558

#print axioms Found.Pnp2558.sumL_eq
#print axioms Found.Pnp2558.sumL_add
#print axioms Found.Pnp2558.stepId
#print axioms Found.Pnp2558.fin_id
#print axioms Found.Pnp2558.key
#print axioms Found.Pnp2558.zz01
#print axioms Found.Pnp2558.zz_congr
#print axioms Found.Pnp2558.zz_zero
#print axioms Found.Pnp2558.blt_self
#print axioms Found.Pnp2558.blt_lt
#print axioms Found.Pnp2558.ss_congr
#print axioms Found.Pnp2558.ss_ext
#print axioms Found.Pnp2558.vanish
#print axioms Found.Pnp2558.zsf_le
#print axioms Found.Pnp2558.f_zero
#print axioms Found.Pnp2558.le7
#print axioms Found.Pnp2558.nzr
#print axioms Found.Pnp2558.nz_mul
#print axioms Found.Pnp2558.nz_pow6
#print axioms Found.Pnp2558.nz_prod
#print axioms Found.Pnp2558.le_cases
#print axioms Found.Pnp2558.prod_zero
#print axioms Found.Pnp2558.sumL_zero
#print axioms Found.Pnp2558.kill
