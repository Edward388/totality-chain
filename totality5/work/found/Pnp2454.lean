/-
  T330 piece 2454. found/Pnp2454 -- InAccD is closed under projections (M8, window 4's accD_proj, 2026-12-21).

  A projection value is a constant or a literal (PL); pr n sends the i-th bit of an image of length pe r n to a
  value read off the input x of length n, and proj (pr n) (pe r n) x is that image. If T is in InAccD and L x =
  T (proj (pr |x|) (pe r |x|) x) with literals only on input positions (PB), then L is in InAccD: substitute the
  formula of each projection value (sgm) into the length-pe r n formula of T. Depth grows by one, the moduli stay,
  and the code grows by the factor n + 3 (len_subK: if every variable i is replaced by a code of length at most
  i + K + 4, a code of length c becomes one of length less than (K + 2) c). The contrapositive turns the open input
  of s5_of_sig3 into a lower bound for any language that projects to sig3 phi (s5_of_proj).
    * PL, pv, PB, sgm, ev_sgm, dp_sgm, mod_sgm, len_sgm, mulb, len_subK, lenL_subK, gen, len_gen, asg_gen,
      asg_gen_ge, proj, pt, acc_proj, s5_of_proj.
  CIC dependence: none.
-/
import found.Pnp2452

namespace Found.Pnp2454

set_option autoImplicit false

open Found.Pnp3 (PE pe pe_comp comp)
open Found.Pnp815 (AF AFL evA dpA)
open Found.Pnp821 (encA encAL)
open Found.Pnp191 (asg)
open Found.Pnp2329 (InAccD)
open Found.Pnp267 (T)
open Found.Pnp1010 (BF)
open Found.Pnp2448 (lenA le_of_add)
open LibAccCompose (substA substL)

/-- A projection value: a constant, or a literal (sign, input position). -/
inductive PL where
  | cst : Bool -> PL
  | lit : Bool -> Nat -> PL

def pv (x : Nat -> Bool) : PL -> Bool
  | .cst b => b
  | .lit true j => x j
  | .lit false j => !(x j)

/-- Literals only read input positions below n. -/
def PB (n : Nat) : PL -> Prop
  | .cst _ => True
  | .lit _ j => j < n

def sgm : PL -> AF
  | .cst true => .andG .nil
  | .cst false => .orG .nil
  | .lit true j => .var j
  | .lit false j => .neg (.var j)

theorem ev_sgm (x : Nat -> Bool) : forall p : PL, evA x (sgm p) = pv x p
  | .cst true => rfl
  | .cst false => rfl
  | .lit true _ => rfl
  | .lit false _ => rfl

theorem dp_sgm : forall p : PL, dpA (sgm p) <= 1
  | .cst true => Nat.le_refl 1
  | .cst false => Nat.le_refl 1
  | .lit true _ => Nat.zero_le 1
  | .lit false _ => Nat.zero_le 1

theorem mod_sgm (M : Nat) : forall p : PL, LibAccModelTr.ModLe M (sgm p)
  | .cst true => Found.Pnp2298.modLe_to M (.andG .nil) True.intro
  | .cst false => Found.Pnp2298.modLe_to M (.orG .nil) True.intro
  | .lit true j => Found.Pnp2298.modLe_to M (.var j) True.intro
  | .lit false j => Found.Pnp2298.modLe_to M (.neg (.var j)) True.intro

theorem len_sgm (n : Nat) : forall p : PL, PB n p -> (encA (sgm p) []).length <= n + 5
  | .cst true, _ => Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 5 n)
  | .cst false, _ => Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 5 n)
  | .lit true j, h => by
    show (Found.Pnp760.unA j []).length + 1 + 1 <= n + 5
    rw [Found.Pnp2321.len_unA_eq]
    show 0 + j + 1 + 1 + 1 <= n + 5
    have ⟨k, hk⟩ := Nat.le.dest h
    rw [<- hk]
    exact le_of_add _ _ (k + 3) (by lib_nat)
  | .lit false j, h => by
    show (Found.Pnp760.unA j []).length + 1 + 1 + 1 + 1 <= n + 5
    rw [Found.Pnp2321.len_unA_eq]
    show 0 + j + 1 + 1 + 1 + 1 + 1 <= n + 5
    have ⟨k, hk⟩ := Nat.le.dest h
    rw [<- hk]
    exact le_of_add _ _ (k + 1) (by lib_nat)

theorem mulb (a b c K : Nat) (h : a <= (K + 2) * b) : a + c <= (K + 2) * (b + c) := by
  have e : (K + 2) * (b + c) = (K + 2) * b + (c + (K + 1) * c) := by lib_nat
  rw [e]
  exact Nat.add_le_add h (Nat.le_add_right c _)

mutual
theorem len_subK (σ : Nat -> AF) (K : Nat) (hσ : forall i, (encA (σ i) []).length <= i + K + 4) :
    forall f : AF, (encA (substA σ f) []).length + 1 <= (K + 2) * (encA f []).length
  | .var i => by
    show (encA (σ i) []).length + 1 <= (K + 2) * ((Found.Pnp760.unA i []).length + 1 + 1)
    rw [Found.Pnp2321.len_unA_eq]
    show (encA (σ i) []).length + 1 <= (K + 2) * (0 + i + 1 + 1 + 1)
    refine Nat.le_trans (Nat.add_le_add_right (hσ i) 1) ?_
    exact le_of_add _ _ (K * i + 2 * K + i + 1) (by lib_nat)
  | .neg f => by
    show (encA (substA σ f) []).length + 1 + 1 + 1 <= (K + 2) * ((encA f []).length + 1 + 1)
    exact mulb _ _ 2 K (len_subK σ K hσ f)
  | .andG l => by
    show (encAL (substL σ l) []).length + 1 + 1 + 1 + 1 <= (K + 2) * ((encAL l []).length + 1 + 1 + 1)
    exact mulb _ _ 3 K (lenL_subK σ K hσ l)
  | .orG l => by
    show (encAL (substL σ l) []).length + 1 + 1 + 1 + 1 <= (K + 2) * ((encAL l []).length + 1 + 1 + 1)
    exact mulb _ _ 3 K (lenL_subK σ K hσ l)
  | .modG m l => by
    show (Found.Pnp760.unA m (encAL (substL σ l) [])).length + 1 + 1 + 1 <=
      (K + 2) * ((Found.Pnp760.unA m (encAL l [])).length + 1 + 1)
    rw [Found.Pnp2321.len_unA_eq, Found.Pnp2321.len_unA_eq]
    have e1 : (encAL (substL σ l) []).length + m + 1 + 1 + 1 + 1 = (encAL (substL σ l) []).length + 1 + (m + 3) := by
      lib_nat
    have e2 : (encAL l []).length + m + 1 + 1 + 1 = (encAL l []).length + (m + 3) := by lib_nat
    rw [e1, e2]
    exact mulb _ _ (m + 3) K (lenL_subK σ K hσ l)
theorem lenL_subK (σ : Nat -> AF) (K : Nat) (hσ : forall i, (encA (σ i) []).length <= i + K + 4) :
    forall l : AFL, (encAL (substL σ l) []).length + 1 <= (K + 2) * (encAL l []).length
  | .nil => le_of_add 2 ((K + 2) * 1) K (by lib_nat)
  | .cons f l => by
    have h1 := len_subK σ K hσ f
    have h2 := lenL_subK σ K hσ l
    show (encA (substA σ f) (encAL (substL σ l) [])).length + 1 + 1 <= (K + 2) * ((encA f (encAL l [])).length + 1)
    rw [lenA (substA σ f), lenA f]
    have e1 : (encA (substA σ f) []).length + (encAL (substL σ l) []).length + 1 + 1 =
      ((encA (substA σ f) []).length + 1) + ((encAL (substL σ l) []).length + 1) := by lib_nat
    rw [e1]
    exact Nat.le_trans (Nat.add_le_add h1 h2) (le_of_add _ _ (K + 2) (by lib_nat))
end

/-- The list g 0, ..., g (k - 1). -/
def gen : Nat -> (Nat -> Bool) -> List Bool
  | 0, _ => []
  | k + 1, g => g 0 :: gen k (fun i => g (i + 1))

theorem len_gen : forall (k : Nat) (g : Nat -> Bool), (gen k g).length = k
  | 0, _ => rfl
  | k + 1, g => congrArg (· + 1) (len_gen k (fun i => g (i + 1)))

theorem asg_gen : forall (k : Nat) (g : Nat -> Bool) (i : Nat), i < k -> asg (gen k g) i = g i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | k + 1, g, i + 1, h => asg_gen k (fun j => g (j + 1)) i (Nat.lt_of_succ_lt_succ h)

theorem asg_gen_ge : forall (k : Nat) (g : Nat -> Bool) (i : Nat), k <= i -> asg (gen k g) i = false
  | 0, _, _, _ => rfl
  | _ + 1, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, g, i + 1, h => asg_gen_ge k (fun j => g (j + 1)) i (Nat.le_of_succ_le_succ h)

/-- The image of x under the projection pr, of length m. -/
def proj (pr : Nat -> PL) (m : Nat) (x : List Bool) : List Bool := gen m (fun i => pv (asg x) (pr i))

theorem pt (x : List Bool) (pr : Nat -> PL) (m i : Nat) :
    evA (asg x) (sgm (cond (Nat.blt i m) (pr i) (.cst false))) = asg (proj pr m x) i := by
  cases hc : Nat.blt i m with
  | true =>
    rw [ev_sgm]
    exact (asg_gen m (fun k => pv (asg x) (pr k)) i (Nat.le_of_ble_eq_true hc)).symm
  | false =>
    rw [ev_sgm]
    have hn : Not (i < m) := fun h => by
      have h1 : Nat.ble (i + 1) m = true := Nat.ble_eq_true_of_le h
      have h2 : true = false := h1.symm.trans hc
      exact Bool.noConfusion h2
    exact (asg_gen_ge m (fun k => pv (asg x) (pr k)) i (Nat.ge_of_not_lt hn)).symm

theorem pb_cond (n : Nat) (p : PL) (h : PB n p) : forall c : Bool, PB n (cond c p (.cst false))
  | true => h
  | false => True.intro

/-- **InAccD is closed under projections**: depth + 1, same moduli, code times n + 3. -/
theorem acc_proj (L T0 : List Bool -> Bool) (r : PE) (pr : Nat -> Nat -> PL) (hb : forall n i, PB n (pr n i))
    (hL : forall x, L x = T0 (proj (pr x.length) (pe r x.length) x)) (hT : InAccD T0) : InAccD L := by
  have ⟨e, d, M, hf⟩ := hT
  refine ⟨.mul (.add .x (.c 3)) (comp e r), d + 1, M, fun n => ?_⟩
  have ⟨f, hl, hd, hm, hv⟩ := hf (pe r n)
  refine ⟨substA (fun i => sgm (cond (Nat.blt i (pe r n)) (pr n i) (.cst false))) f, ?_, ?_, ?_, ?_⟩
  · have hσ : forall i, (encA (sgm (cond (Nat.blt i (pe r n)) (pr n i) (.cst false))) []).length <= i + (n + 1) + 4 :=
      fun i => Nat.le_trans (len_sgm n _ (pb_cond n _ (hb n i) _)) (le_of_add _ _ i (by lib_nat))
    have hs := len_subK _ (n + 1) hσ f
    have hp : pe (.mul (.add .x (.c 3)) (comp e r)) n = (n + 1 + 2) * pe e (pe r n) := by
      show (n + 3) * pe (comp e r) n = _
      rw [pe_comp]
    rw [hp]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans hs (Nat.mul_le_mul_left _ hl))
  · exact Nat.le_trans (LibAccCompose.dp_sub _ 1 (fun i => dp_sgm _) f) (Nat.add_le_add_right hd 1)
  · exact Found.Pnp2298.modLe_of M _ (LibAccCompose.mod_sub _ M (fun i => mod_sgm M _) f (Found.Pnp2298.modLe_to M f hm))
  · intro x hx
    rw [LibAccCompose.ev_sub]
    have hc : evA (fun i => evA (asg x) (sgm (cond (Nat.blt i (pe r n)) (pr n i) (.cst false)))) f =
        evA (asg (proj (pr n) (pe r n) x)) f :=
      LibAccCompose.ev_congr _ _ (fun i => pt x (pr n) (pe r n) i) f
    rw [hc, hv (proj (pr n) (pe r n) x) (len_gen _ _), hL x, hx]

/-- A language that projects to sig3 phi and lies outside InAccD gives S5. -/
theorem s5_of_proj (phi : List Bool -> Bool) (hphi : BF T phi) (L : List Bool -> Bool) (r : PE)
    (pr : Nat -> Nat -> PL) (hb : forall n i, PB n (pr n i))
    (hL : forall x, L x = Found.Pnp2452.sig3 phi (proj (pr x.length) (pe r x.length) x)) (hn : Not (InAccD L)) :
    Found.Pnp2329.S5 :=
  Found.Pnp2452.s5_of_sig3 phi hphi (fun h => hn (acc_proj L _ r pr hb hL h))

end Found.Pnp2454

#print axioms Found.Pnp2454.ev_sgm
#print axioms Found.Pnp2454.dp_sgm
#print axioms Found.Pnp2454.mod_sgm
#print axioms Found.Pnp2454.len_sgm
#print axioms Found.Pnp2454.mulb
#print axioms Found.Pnp2454.len_subK
#print axioms Found.Pnp2454.lenL_subK
#print axioms Found.Pnp2454.len_gen
#print axioms Found.Pnp2454.asg_gen
#print axioms Found.Pnp2454.asg_gen_ge
#print axioms Found.Pnp2454.pt
#print axioms Found.Pnp2454.pb_cond
#print axioms Found.Pnp2454.acc_proj
#print axioms Found.Pnp2454.s5_of_proj
