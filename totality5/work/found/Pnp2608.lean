/-
  T330 piece 2608. found/Pnp2608 -- W53 correction, piece R4b: the depth-2 MOD_6 circuit of IKK computes AND_n.
  IKK Prop. 3.1 (arXiv:2106.02947; original checked) for m = 6: with G1 = g1L n (2^nu - 1) (MOD_3 gates) and
  G2 = g2L n (3^mu - 1) (MOD_2 gates) from Pnp2606, the gate list ikk = G1 G1 G1 G2 G2 under the MOD_6^{0} top
  computes AND_n whenever n < 2^nu 3^mu (and_ikk), and every gate has period 6 in its value (per_ikk), which is the
  form of Pnp2590.w53c_and. The divisibility step: dz nu z and dz3 mu z = 1 force z = 2^nu 3^mu q (dz_three,
  dz_mul, dz3_mul), so z <= n < 2^nu 3^mu gives z = 0.
    * r3q, dz3_mul, dz_three, dz_three_pow, dz_mul, cntY_le, and_cnt, isO, isZ_one, isO_eq, P6, mem_app, p6_app,
      p6_gsM, p6_catS, p6_g1L, p6_pg, p6_mult, p6_hL, p6_catH, p6_dup, p6_g2L, ikk, cnt_ikk, per_ikk, zero_of, and_ikk.
  CIC dependence: none.
-/
import found.Pnp2606
namespace Found.Pnp2608
set_option autoImplicit false
open LibMod (md)
open LibAccDagAnd (andB)
open Found.Pnp2587 (F3 add neg)
open Found.Pnp2588 (ofN)
open Found.Pnp2589 (cnt)
open Found.Pnp2579 (Gate)
open Found.Pnp2595 (ev hf dz mm cntY ev_dbl hf_dbl ev_dbl1 hf_dbl1 par_split dz_zero sub)
open Found.Pnp2602 (r3 q3 dz3 mm3 dz3_zero ev_three)
open Found.Pnp2604 (hL subsL mult pg cnt_app)
open Found.Pnp2606 (g1L g2L catS catH dup isZ ev_g1 ofN_g2 top6)

theorem r3q : forall w, w = 3 * q3 w + r3 w
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | w + 3 => by
    show w + 3 = 3 * (q3 w + 1) + r3 w
    have e := r3q w
    have e2 : 3 * (q3 w + 1) + r3 w = (3 * q3 w + r3 w) + 3 := by lib_nat
    rw [e2, <- e]

theorem dz3_mul : forall (mu w : Nat), dz3 mu w = F3.o -> Exists fun q => w = q * 3 ^ mu
  | 0, w, _ => ⟨w, (Nat.mul_one w).symm⟩
  | mu + 1, w, h => by
    have h' : cond (Nat.beq (r3 w) 0) (dz3 mu (q3 w)) F3.z = F3.o := h
    cases hb : Nat.beq (r3 w) 0 with
    | false => rw [hb] at h'; cases h'
    | true =>
      rw [hb] at h'
      obtain ⟨q, e⟩ := dz3_mul mu (q3 w) h'
      have r0 : r3 w = 0 := Nat.eq_of_beq_eq_true hb
      refine ⟨q, ?_⟩
      have ew := r3q w
      rw [r0, Nat.add_zero, e] at ew
      rw [ew, Nat.pow_succ]; lib_nat

theorem dz_three : forall (nu w : Nat), dz nu (3 * w) = dz nu w
  | 0, _ => rfl
  | nu + 1, w => by
    show (ev (3 * w) && dz nu (hf (3 * w))) = (ev w && dz nu (hf w))
    rw [ev_three]
    cases par_split w with
    | inl h =>
      obtain ⟨a, e⟩ := h
      have e3 : 3 * w = 2 * (3 * a) := by rw [e]; lib_nat
      rw [e3, hf_dbl, e, hf_dbl, dz_three nu a]
    | inr h =>
      obtain ⟨a, e⟩ := h
      rw [e, ev_dbl1]; rfl

theorem dz_three_pow (nu : Nat) : forall (mu q : Nat), dz nu (q * 3 ^ mu) = dz nu q
  | 0, q => by rw [Nat.pow_zero, Nat.mul_one]
  | mu + 1, q => by
    have e : q * 3 ^ (mu + 1) = 3 * (q * 3 ^ mu) := by rw [Nat.pow_succ]; lib_nat
    rw [e, dz_three, dz_three_pow nu mu q]

theorem dz_mul : forall (nu w : Nat), dz nu w = true -> Exists fun q => w = q * 2 ^ nu
  | 0, w, _ => ⟨w, (Nat.mul_one w).symm⟩
  | nu + 1, w, h => by
    have h' : (ev w && dz nu (hf w)) = true := h
    cases par_split w with
    | inl hw =>
      obtain ⟨a, e⟩ := hw
      rw [e, ev_dbl, hf_dbl] at h'
      obtain ⟨q, eq⟩ := dz_mul nu a h'
      refine ⟨q, ?_⟩
      rw [e, eq, Nat.pow_succ]; lib_nat
    | inr hw =>
      obtain ⟨a, e⟩ := hw
      rw [e, ev_dbl1] at h'; cases h'

theorem cntY_le (y : Nat -> Bool) : forall n, cntY y n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show cntY y n + cond (y n) 1 0 ≤ n + 1
    cases y n with
    | true => exact Nat.succ_le_succ (cntY_le y n)
    | false => exact Nat.le_succ_of_le (cntY_le y n)

theorem and_cnt (x : Nat -> Bool) : forall n, andB x n = Nat.beq (cntY (fun i => !x i) n) 0
  | 0 => rfl
  | n + 1 => by
    show (andB x n && x n) = Nat.beq (cntY (fun i => !x i) n + cond (!x n) 1 0) 0
    rw [and_cnt x n]
    cases x n with
    | true => show (Nat.beq (cntY _ n) 0 && true) = Nat.beq (cntY _ n + 0) 0; cases Nat.beq (cntY (fun i => !x i) n) 0 <;> rfl
    | false => show (Nat.beq (cntY _ n) 0 && false) = Nat.beq (cntY _ n + 1) 0; cases Nat.beq (cntY (fun i => !x i) n) 0 <;> rfl

def isO : F3 -> Bool
  | F3.z => false
  | F3.o => true
  | F3.t => false

theorem isZ_one (d : F3) : isZ (add F3.o (neg d)) = isO d := by cases d <;> rfl

theorem isO_eq (d : F3) (h : isO d = true) : d = F3.o := by
  cases d with
  | z => cases h
  | o => rfl
  | t => cases h

/-- Every gate of the list has period 6 in its value. -/
def P6 (gs : List Gate) : Prop := forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v

theorem mem_app {A : Type} (a : A) : forall l1 l2 : List A, List.Mem a (l1 ++ l2) -> List.Mem a l1 \/ List.Mem a l2
  | [], _, h => Or.inr h
  | b :: l1, l2, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 =>
      cases mem_app a l1 l2 h2 with
      | inl h3 => exact Or.inl (List.Mem.tail _ h3)
      | inr h3 => exact Or.inr h3

theorem p6_app (A B : List Gate) (ha : P6 A) (hb : P6 B) : P6 (A ++ B) := fun g h v => by
  cases mem_app g A B h with
  | inl h1 => exact ha g h1 v
  | inr h1 => exact hb g h1 v

theorem p6_gsM (S : List Nat) : P6 (Found.Pnp2599.gsM S) := fun g h v => by
  obtain ⟨b, _, e⟩ := Found.Pnp2599.mem_map' (Found.Pnp2599.gate S) g _ h
  rw [e]
  have e2 : v + 6 = (v + 3) + 3 := rfl
  rw [e2, Found.Pnp2599.per_gsM, Found.Pnp2599.per_gsM]

theorem p6_catS : forall l : List (List Nat), P6 (catS l)
  | [] => fun _ h => nomatch h
  | S :: l => p6_app _ _ (p6_gsM S) (p6_catS l)

theorem p6_g1L (n : Nat) : forall m, P6 (g1L n m)
  | 0 => fun _ h => nomatch h
  | m + 1 => p6_app _ _ (p6_g1L n m) (p6_catS _)

theorem p6_pg (T : List Nat) (v : Nat) : (pg T).2 (v + 6) = (pg T).2 v := by
  have e2 : v + 6 = ((v + 2) + 2) + 2 := rfl
  rw [e2, Found.Pnp2604.per_pg, Found.Pnp2604.per_pg, Found.Pnp2604.per_pg]

theorem p6_mult (S T : List Nat) : P6 (mult S T) := fun g h v => by
  have h' : List.Mem g (cond (ev (S.length + T.length)) [pg T] [pg T, pg T]) := h
  cases hb : ev (S.length + T.length) with
  | true =>
    have h1 : List.Mem g [pg T] := by rw [hb] at h'; exact h'
    cases h1 with
    | head => exact p6_pg T v
    | tail _ h2 => exact nomatch h2
  | false =>
    have h1 : List.Mem g [pg T, pg T] := by rw [hb] at h'; exact h'
    cases h1 with
    | head => exact p6_pg T v
    | tail _ h2 =>
      cases h2 with
      | head => exact p6_pg T v
      | tail _ h3 => exact nomatch h3

theorem p6_hL (S : List Nat) : forall Ts : List (List Nat), P6 (hL S Ts)
  | [] => fun _ h => nomatch h
  | T :: Ts => p6_app _ _ (p6_mult S T) (p6_hL S Ts)

theorem p6_catH : forall l : List (List Nat), P6 (catH l)
  | [] => fun _ h => nomatch h
  | S :: l => p6_app _ _ (p6_hL S (subsL S)) (p6_catH l)

theorem p6_dup (m : Nat) (H : List Gate) (hH : P6 H) : P6 (dup m H) := by
  show P6 (cond (ev m) H (H ++ H))
  cases ev m with
  | true => exact hH
  | false => exact p6_app H H hH hH

theorem p6_g2L (n : Nat) : forall m, P6 (g2L n m)
  | 0 => fun _ h => nomatch h
  | m + 1 => p6_app _ _ (p6_g2L n m) (p6_dup _ _ (p6_catH _))

/-- The IKK gate list: G1 three times, G2 twice. -/
def ikk (n nu mu : Nat) : List Gate :=
  g1L n (mm nu) ++ g1L n (mm nu) ++ g1L n (mm nu) ++ (g2L n (mm3 mu) ++ g2L n (mm3 mu))

theorem cnt_ikk (n nu mu : Nat) (x : Nat -> Bool) :
    cnt n x (ikk n nu mu) = cnt n x (g1L n (mm nu)) + cnt n x (g1L n (mm nu)) + cnt n x (g1L n (mm nu)) +
      (cnt n x (g2L n (mm3 mu)) + cnt n x (g2L n (mm3 mu))) := by
  unfold ikk
  rw [cnt_app, cnt_app, cnt_app, cnt_app]

theorem per_ikk (n nu mu : Nat) : forall g, List.Mem g (ikk n nu mu) -> forall v, g.2 (v + 6) = g.2 v :=
  p6_app _ _ (p6_app _ _ (p6_app _ _ (p6_g1L n _) (p6_g1L n _)) (p6_g1L n _)) (p6_app _ _ (p6_g2L n _) (p6_g2L n _))

theorem zero_of (nu mu z : Nat) (h1 : dz nu z = true) (h2 : dz3 mu z = F3.o) (hz : z < 2 ^ nu * 3 ^ mu) : z = 0 := by
  obtain ⟨q, e⟩ := dz3_mul mu z h2
  rw [e, dz_three_pow] at h1
  obtain ⟨r, e2⟩ := dz_mul nu q h1
  rw [e, e2] at hz ⊢
  cases r with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]
  | succ r =>
    apply False.elim
    have c : 2 ^ nu * 3 ^ mu ≤ (r + 1) * 2 ^ nu * 3 ^ mu := by
      have e3 : (r + 1) * 2 ^ nu * 3 ^ mu = 2 ^ nu * 3 ^ mu + r * (2 ^ nu * 3 ^ mu) := by lib_nat
      rw [e3]; exact Nat.le_add_right _ _
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hz c)

/-- **IKK Prop. 3.1, m = 6: the depth-2 MOD_6 circuit (top accepts 0) computes AND_n when n < 2^nu 3^mu.** -/
theorem and_ikk (n nu mu : Nat) (hn : n < 2 ^ nu * 3 ^ mu) (x : Nat -> Bool) :
    Nat.beq (md 6 (0 + cnt n x (ikk n nu mu))) 0 = andB x n := by
  rw [Nat.zero_add, cnt_ikk, top6, ev_g1, ofN_g2, isZ_one, and_cnt]
  have hz := cntY_le (fun i => !x i) n
  generalize cntY (fun i => !x i) n = z at hz ⊢
  cases h1 : dz nu z with
  | false =>
    show false = Nat.beq z 0
    cases z with
    | zero => rw [dz_zero] at h1; cases h1
    | succ z => rfl
  | true =>
    cases h2 : isO (dz3 mu z) with
    | false =>
      show false = Nat.beq z 0
      cases z with
      | zero => rw [dz3_zero] at h2; cases h2
      | succ z => rfl
    | true =>
      show true = Nat.beq z 0
      rw [zero_of nu mu z h1 (isO_eq _ h2) (Nat.lt_of_le_of_lt hz hn)]; rfl

end Found.Pnp2608

#print axioms Found.Pnp2608.r3q
#print axioms Found.Pnp2608.dz3_mul
#print axioms Found.Pnp2608.dz_three
#print axioms Found.Pnp2608.dz_three_pow
#print axioms Found.Pnp2608.dz_mul
#print axioms Found.Pnp2608.cntY_le
#print axioms Found.Pnp2608.and_cnt
#print axioms Found.Pnp2608.isZ_one
#print axioms Found.Pnp2608.isO_eq
#print axioms Found.Pnp2608.mem_app
#print axioms Found.Pnp2608.p6_app
#print axioms Found.Pnp2608.p6_gsM
#print axioms Found.Pnp2608.p6_catS
#print axioms Found.Pnp2608.p6_g1L
#print axioms Found.Pnp2608.p6_pg
#print axioms Found.Pnp2608.p6_mult
#print axioms Found.Pnp2608.p6_hL
#print axioms Found.Pnp2608.p6_catH
#print axioms Found.Pnp2608.p6_dup
#print axioms Found.Pnp2608.p6_g2L
#print axioms Found.Pnp2608.cnt_ikk
#print axioms Found.Pnp2608.per_ikk
#print axioms Found.Pnp2608.zero_of
#print axioms Found.Pnp2608.and_ikk
