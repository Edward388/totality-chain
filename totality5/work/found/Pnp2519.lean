/-
  T330 piece 2519. found/Pnp2519 -- normal circuits with short descriptions (chain 6-7, CollapseP step 2).
  Avoids: the circuit size sizeC of Pnp679 counts AND / OR gates and wires only, so a circuit of small size can have
  a long description encD (chains of negations, variable and wire numbers out of range). The collapse needs the
  description of a circuit as part of an NP input, so its length must be polynomial in the size.
  nrm n p b g puts the formula g of wire p into negation normal form with polarity b (negations only on variables),
  and replaces an input number >= n or a wire number >= p by the constant it reads (false, up to the polarity).
  It keeps the value (ev_nrm) and the gate count (gates_nrm), and its code has lf <= (2 gates + 1)(n + p + 7)
  (lf_nrm). normC n C o adds one constant wire for an output number out of range. So for every circuit C of size s
  and output o there is a circuit C' and output o' with the same value on every input of length n, size <= s + 1,
  and |encD C' o'| <= (s + 1)((2s + 1)(n + s + 7) + 1) + s + 2 (norm).
    * ltB, ltB_t, ltB_f, xb, pl, nrm, ev_pl, rdW_ge, ev_nrm, gates_pl, gates_nrm, ar3, leaf, lf_nrm, nrmC, len_nrmC, acc_nrm, size_nrmC,
      all_nrmC, rdW_last, rdW_asg, len_le_size, norm.
  CIC dependence: none.
-/
import found.Pnp2321
import found.Pnp2436
import lib.Semi

namespace Found.Pnp2519

set_option autoImplicit false

open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC len_accC evalC_app nthW_app)
open Found.Pnp760 (encD)
open Found.Pnp2321 (lf sumG lenD allB allB_app sumG_le)
open Found.Pnp191 (asg)
open Found.Pnp650 (len_app)

def ltB : Nat -> Nat -> Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => ltB a b

theorem ltB_t : forall a b : Nat, ltB a b = true -> a < b
  | 0, 0, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | 0, _ + 1, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (ltB_t a b h)

theorem ltB_f : forall a b : Nat, ltB a b = false -> b <= a
  | _, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => Bool.noConfusion (show true = false from h)
  | a + 1, b + 1, h => Nat.succ_le_succ (ltB_f a b h)

def xb (a : Bool) : Bool -> Bool
  | false => a
  | true => !a

def pl {V : Type} : Bool -> FmV V -> FmV V
  | false, f => f
  | true, f => .neg f

/-- Negation normal form of the formula of wire p with polarity b; out-of-range numbers become constants. -/
def nrm (n p : Nat) : Bool -> FmV (Sum Nat Nat) -> FmV (Sum Nat Nat)
  | b, .var (.inl i) => cond (ltB i n) (pl b (FmV.var (Sum.inl i))) (FmV.cst b)
  | b, .var (.inr w) => cond (ltB w p) (pl b (FmV.var (Sum.inr w))) (FmV.cst b)
  | b, .cst c => .cst (xb c b)
  | b, .neg f => nrm n p (!b) f
  | false, .and f g => .and (nrm n p false f) (nrm n p false g)
  | true, .and f g => .or (nrm n p true f) (nrm n p true g)
  | false, .or f g => .or (nrm n p false f) (nrm n p false g)
  | true, .or f g => .and (nrm n p true f) (nrm n p true g)

theorem ev_pl {V : Type} (a : V -> Bool) (f : FmV V) : forall b : Bool, evV a (pl b f) = xb (evV a f) b
  | false => rfl
  | true => rfl

theorem rdW_ge : forall (vs : List Bool) (w : Nat), vs.length <= w -> rdW vs w = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: vs, w + 1, h => rdW_ge vs w (Nat.le_of_succ_le_succ h)

theorem ev_nrm (x : Nat -> Bool) (n : Nat) (hx : forall i, n <= i -> x i = false) (vs : List Bool) :
    forall (b : Bool) (g : FmV (Sum Nat Nat)), evV (rdV x vs) (nrm n vs.length b g) = xb (evV (rdV x vs) g) b
  | b, .var (.inl i) => by
    show evV (rdV x vs) (cond (ltB i n) (pl b (FmV.var (Sum.inl i))) (FmV.cst b)) = xb (x i) b
    cases h : ltB i n with
    | true => exact ev_pl _ _ b
    | false => rw [hx i (ltB_f i n h)]; cases b <;> rfl
  | b, .var (.inr w) => by
    show evV (rdV x vs) (cond (ltB w vs.length) (pl b (FmV.var (Sum.inr w))) (FmV.cst b)) = xb (rdW vs w) b
    cases h : ltB w vs.length with
    | true => exact ev_pl _ _ b
    | false => rw [rdW_ge vs w (ltB_f w vs.length h)]; cases b <;> rfl
  | b, .cst c => rfl
  | b, .neg f => by
    show evV (rdV x vs) (nrm n vs.length (!b) f) = xb (!(evV (rdV x vs) f)) b
    rw [ev_nrm x n hx vs (!b) f]
    generalize evV (rdV x vs) f = v
    cases b <;> cases v <;> rfl
  | false, .and f g => by
    show (evV (rdV x vs) (nrm n vs.length false f) && evV (rdV x vs) (nrm n vs.length false g)) =
      (evV (rdV x vs) f && evV (rdV x vs) g)
    rw [ev_nrm x n hx vs false f, ev_nrm x n hx vs false g]
    rfl
  | true, .and f g => by
    show (evV (rdV x vs) (nrm n vs.length true f) || evV (rdV x vs) (nrm n vs.length true g)) =
      !(evV (rdV x vs) f && evV (rdV x vs) g)
    rw [ev_nrm x n hx vs true f, ev_nrm x n hx vs true g]
    generalize evV (rdV x vs) f = u; generalize evV (rdV x vs) g = v
    cases u <;> cases v <;> rfl
  | false, .or f g => by
    show (evV (rdV x vs) (nrm n vs.length false f) || evV (rdV x vs) (nrm n vs.length false g)) =
      (evV (rdV x vs) f || evV (rdV x vs) g)
    rw [ev_nrm x n hx vs false f, ev_nrm x n hx vs false g]
    rfl
  | true, .or f g => by
    show (evV (rdV x vs) (nrm n vs.length true f) && evV (rdV x vs) (nrm n vs.length true g)) =
      !(evV (rdV x vs) f || evV (rdV x vs) g)
    rw [ev_nrm x n hx vs true f, ev_nrm x n hx vs true g]
    generalize evV (rdV x vs) f = u; generalize evV (rdV x vs) g = v
    cases u <;> cases v <;> rfl

theorem gates_pl {V : Type} (f : FmV V) : forall b : Bool, gatesV (pl b f) = gatesV f
  | false => rfl
  | true => rfl

theorem gates_nrm (n p : Nat) : forall (b : Bool) (g : FmV (Sum Nat Nat)), gatesV (nrm n p b g) = gatesV g
  | b, .var (.inl i) => by
    show gatesV (cond (ltB i n) (pl b (FmV.var (Sum.inl i))) (FmV.cst b)) = 0
    cases ltB i n with
    | true => exact gates_pl _ b
    | false => rfl
  | b, .var (.inr w) => by
    show gatesV (cond (ltB w p) (pl b (FmV.var (Sum.inr w))) (FmV.cst b)) = 0
    cases ltB w p with
    | true => exact gates_pl _ b
    | false => rfl
  | b, .cst c => rfl
  | b, .neg f => gates_nrm n p (!b) f
  | false, .and f g => by
    show gatesV (nrm n p false f) + gatesV (nrm n p false g) + 1 = _
    rw [gates_nrm n p false f, gates_nrm n p false g]; rfl
  | true, .and f g => by
    show gatesV (nrm n p true f) + gatesV (nrm n p true g) + 1 = _
    rw [gates_nrm n p true f, gates_nrm n p true g]; rfl
  | false, .or f g => by
    show gatesV (nrm n p false f) + gatesV (nrm n p false g) + 1 = _
    rw [gates_nrm n p false f, gates_nrm n p false g]; rfl
  | true, .or f g => by
    show gatesV (nrm n p true f) + gatesV (nrm n p true g) + 1 = _
    rw [gates_nrm n p true f, gates_nrm n p true g]; rfl

theorem ar3 (A B a b c : Nat) (hA : A <= (2 * a + 1) * c) (hB : B <= (2 * b + 1) * c) (hc : 3 <= c) :
    A + B + 3 <= (2 * (a + b + 1) + 1) * c := by
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add hA hB) hc)
  apply Nat.le_of_eq
  generalize c = C; lib_nat

theorem leaf (i k c : Nat) (h : i < k) (hc : k + 7 <= c) : forall b : Bool,
    lf (pl b (FmV.var (Sum.inl i))) <= c /\ lf (pl b (FmV.var (Sum.inr i))) <= c
  | false => ⟨Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt h) 4) (Nat.le_trans (Nat.add_le_add_left
      (Nat.le_add_right 4 3) k) hc),
      Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt h) 4) (Nat.le_trans (Nat.add_le_add_left
      (Nat.le_add_right 4 3) k) hc)⟩
  | true => ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_of_lt h) 4) 3) hc,
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_of_lt h) 4) 3) hc⟩

theorem lf_nrm (n p : Nat) : forall (b : Bool) (g : FmV (Sum Nat Nat)),
    lf (nrm n p b g) <= (2 * gatesV g + 1) * (n + p + 7)
  | b, .var (.inl i) => by
    show lf (cond (ltB i n) (pl b (FmV.var (Sum.inl i))) (FmV.cst b)) <= 1 * (n + p + 7)
    rw [Nat.one_mul]
    cases h : ltB i n with
    | true => exact (leaf i n (n + p + 7) (ltB_t i n h)
        (Nat.add_le_add_right (Nat.le_add_right n p) 7) b).1
    | false => exact Nat.le_trans (Nat.le_add_left 3 4) (Nat.le_add_left 7 (n + p))
  | b, .var (.inr w) => by
    show lf (cond (ltB w p) (pl b (FmV.var (Sum.inr w))) (FmV.cst b)) <= 1 * (n + p + 7)
    rw [Nat.one_mul]
    cases h : ltB w p with
    | true => exact (leaf w p (n + p + 7) (ltB_t w p h)
        (Nat.add_le_add_right (Nat.le_add_left p n) 7) b).2
    | false => exact Nat.le_trans (Nat.le_add_left 3 4) (Nat.le_add_left 7 (n + p))
  | b, .cst c => by
    show 3 <= 1 * (n + p + 7)
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.le_add_left 3 4) (Nat.le_add_left 7 (n + p))
  | b, .neg f => lf_nrm n p (!b) f
  | false, .and f g => ar3 _ _ _ _ _ (lf_nrm n p false f) (lf_nrm n p false g)
      (Nat.le_trans (Nat.le_add_left 3 4) (Nat.le_add_left 7 (n + p)))
  | true, .and f g => ar3 _ _ _ _ _ (lf_nrm n p true f) (lf_nrm n p true g)
      (Nat.le_trans (Nat.le_add_left 3 4) (Nat.le_add_left 7 (n + p)))
  | false, .or f g => ar3 _ _ _ _ _ (lf_nrm n p false f) (lf_nrm n p false g)
      (Nat.le_trans (Nat.le_add_left 3 4) (Nat.le_add_left 7 (n + p)))
  | true, .or f g => ar3 _ _ _ _ _ (lf_nrm n p true f) (lf_nrm n p true g)
      (Nat.le_trans (Nat.le_add_left 3 4) (Nat.le_add_left 7 (n + p)))

/-- Normalize every wire; k is the number of the first wire. -/
def nrmC (n : Nat) : Nat -> Circ -> Circ
  | _, [] => []
  | k, g :: C => nrm n k false g :: nrmC n (k + 1) C

theorem len_nrmC (n : Nat) : forall (k : Nat) (C : Circ), (nrmC n k C).length = C.length
  | _, [] => rfl
  | k, _ :: C => congrArg Nat.succ (len_nrmC n (k + 1) C)

theorem acc_nrm (x : Nat -> Bool) (n : Nat) (hx : forall i, n <= i -> x i = false) :
    forall (C : Circ) (vs : List Bool), accC x vs (nrmC n vs.length C) = accC x vs C
  | [], _ => rfl
  | g :: C, vs => by
    show accC x (vs ++ [evV (rdV x vs) (nrm n vs.length false g)]) (nrmC n (vs.length + 1) C) =
      accC x (vs ++ [evV (rdV x vs) g]) C
    rw [ev_nrm x n hx vs false g]
    have e : (vs ++ [xb (evV (rdV x vs) g) false]).length = vs.length + 1 := len_app vs _
    rw [← e]
    exact acc_nrm x n hx C _

theorem size_nrmC (n : Nat) : forall (k : Nat) (C : Circ), sizeC (nrmC n k C) = sizeC C
  | _, [] => rfl
  | k, g :: C => by
    show gatesV (nrm n k false g) + 1 + sizeC (nrmC n (k + 1) C) = gatesV g + 1 + sizeC C
    rw [gates_nrm, size_nrmC n (k + 1) C]

theorem all_nrmC (n s : Nat) : forall (C : Circ) (k : Nat), k + sizeC C <= s ->
    allB ((2 * s + 1) * (n + s + 7)) (nrmC n k C)
  | [], _, _ => True.intro
  | g :: C, k, h => by
    have h' : k + (gatesV g + 1 + sizeC C) <= s := h
    have e : k + (gatesV g + 1 + sizeC C) = (k + 1 + sizeC C) + gatesV g := by
      generalize gatesV g = G; generalize sizeC C = Z; lib_nat
    rw [e] at h'
    have hG : gatesV g <= s := Nat.le_trans (Nat.le_add_left _ _) h'
    have hk : k <= s := Nat.le_trans (Nat.le_trans (Nat.le_succ k) (Nat.le_add_right _ _))
      (Nat.le_trans (Nat.le_add_right _ _) h')
    have h3 : k + 1 + sizeC C <= s := Nat.le_trans (Nat.le_add_right _ _) h'
    exact ⟨Nat.le_trans (lf_nrm n k false g) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hG) 1)
      (Nat.add_le_add_right (Nat.add_le_add_left hk n) 7)), all_nrmC n s C (k + 1) h3⟩

theorem rdW_last : forall (vs : List Bool) (b : Bool), rdW (vs ++ [b]) vs.length = b
  | [], _ => rfl
  | _ :: vs, b => rdW_last vs b

theorem rdW_asg : forall (l : List Bool) (i : Nat), rdW l i = asg l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => rdW_asg l i

theorem len_le_size : forall C : Circ, C.length <= sizeC C
  | [] => Nat.le_refl 0
  | g :: C => by
    show C.length + 1 <= gatesV g + 1 + sizeC C
    have e : gatesV g + 1 + sizeC C = (sizeC C + 1) + gatesV g := by
      generalize gatesV g = G; generalize sizeC C = Z; lib_nat
    rw [e]
    exact Nat.le_trans (Nat.succ_le_succ (len_le_size C)) (Nat.le_add_right _ _)

/-- **Every circuit has a normal form with a description of length polynomial in its size.** -/
theorem norm (n : Nat) (C : Circ) (o : Nat) : Exists fun C' : Circ => Exists fun o' : Nat =>
    sizeC C' <= sizeC C + 1 /\
    (encD C' o').length <= (sizeC C + 1) * ((2 * sizeC C + 1) * (n + sizeC C + 7) + 1) + sizeC C + 2 /\
    forall x : List Bool, x.length = n -> rdW (evalC (asg x) C') o' = rdW (evalC (asg x) C) o := by
  refine ⟨nrmC n 0 C ++ [FmV.cst false], cond (ltB o C.length) o C.length, ?_, ?_, ?_⟩
  · have e : sizeC (nrmC n 0 C ++ [FmV.cst false]) = sizeC (nrmC n 0 C) + 1 := by
      have g : forall D : Circ, sizeC (D ++ [FmV.cst false]) = sizeC D + 1 := by
        intro D
        induction D with
        | nil => rfl
        | cons g D ih =>
          show gatesV g + 1 + sizeC (D ++ [FmV.cst false]) = gatesV g + 1 + sizeC D + 1
          rw [ih]
          exact (Nat.add_assoc _ _ _).symm
      exact g _
    rw [e, size_nrmC]; exact Nat.le_refl _
  · rw [lenD]
    have hA : allB ((2 * sizeC C + 1) * (n + sizeC C + 7)) (nrmC n 0 C ++ [FmV.cst false]) :=
      allB_app _ _ _ (all_nrmC n (sizeC C) C 0 (Nat.le_of_eq (Nat.zero_add _)))
        ⟨Nat.le_trans (Nat.le_add_left 3 4) (Nat.le_trans (Nat.le_add_left 7 (n + sizeC C))
          (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_add_left 1 _)))),
         True.intro⟩
    have hS := sumG_le _ _ hA
    have hl : (nrmC n 0 C ++ [FmV.cst false]).length = C.length + 1 := by rw [len_app, len_nrmC]; rfl
    rw [hl] at hS
    have hC := len_le_size C
    have ho : cond (ltB o C.length) o C.length <= sizeC C := by
      cases h : ltB o C.length with
      | true => exact Nat.le_trans (Nat.le_of_lt (ltB_t o C.length h)) hC
      | false => exact hC
    have t := Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans hS (Nat.mul_le_mul_right _ (Nat.succ_le_succ hC))) ho) 2
    exact Nat.le_trans t (Nat.le_of_eq (Nat.add_assoc _ _ _))
  · intro x hx
    have hx' : forall i, n <= i -> asg x i = false := fun i hi =>
      Found.Pnp2436.asg_ge x i (hx ▸ hi)
    have e1 : evalC (asg x) (nrmC n 0 C) = evalC (asg x) C := acc_nrm (asg x) n hx' C []
    rw [evalC_app, e1]
    show rdW (evalC (asg x) C ++ [evV (rdV (asg x) (evalC (asg x) C)) (.cst false)]) _ = _
    have hl : (evalC (asg x) C).length = C.length := by
      show (accC (asg x) [] C).length = C.length
      rw [len_accC]; exact Nat.zero_add _
    cases h : ltB o C.length with
    | true =>
      exact nthW_app _ _ o (hl ▸ ltB_t o C.length h)
    | false =>
      show rdW (evalC (asg x) C ++ [false]) C.length = _
      rw [rdW_ge _ o (hl ▸ ltB_f o C.length h), ← hl, rdW_last]

end Found.Pnp2519

#print axioms Found.Pnp2519.ltB_t
#print axioms Found.Pnp2519.ltB_f
#print axioms Found.Pnp2519.ev_pl
#print axioms Found.Pnp2519.rdW_ge
#print axioms Found.Pnp2519.ev_nrm
#print axioms Found.Pnp2519.gates_pl
#print axioms Found.Pnp2519.gates_nrm
#print axioms Found.Pnp2519.ar3
#print axioms Found.Pnp2519.leaf
#print axioms Found.Pnp2519.lf_nrm
#print axioms Found.Pnp2519.len_nrmC
#print axioms Found.Pnp2519.acc_nrm
#print axioms Found.Pnp2519.size_nrmC
#print axioms Found.Pnp2519.all_nrmC
#print axioms Found.Pnp2519.rdW_last
#print axioms Found.Pnp2519.rdW_asg
#print axioms Found.Pnp2519.len_le_size
#print axioms Found.Pnp2519.norm
