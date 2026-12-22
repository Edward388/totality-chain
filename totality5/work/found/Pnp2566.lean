/-
  T330 piece 2566. found/Pnp2566 -- W53 attack (d), step D3b: a short-term XOR cannot be a MOD_3-type symmetric
  function. If an XOR of functions of at most d variables each equals F (weight of the first m inputs), then the
  (d+1)-th difference of F vanishes on 0..m (dl_of_xor: the cube derivative of a symmetric function along fresh
  directions is the weight difference, cd_sym, taken at the prefix point of weight w along w, ..., w+d). With
  Pnp2564.const_of_dl: if moreover F has period 3 on 0..m, 2^a = j + (d+1) and 2^a + 2 <= m, then F is constant on
  0..m (short_xor_const) -- so a non-constant MOD_3-type symmetric function needs a term with more than 2^a - 1 >= d
  variables.
    * wt, wt_set, pre, wt_all, wt_pre, rng, mem_rng, nd_rng, cd_sym, dl_of_xor, short_xor_const.
  CIC dependence: none.
-/
import found.Pnp2565
import lib.acc.AccMod2Affine
namespace Found.Pnp2566
set_option autoImplicit false
open LibAccMod2Affine (sw sw_congr)
open Found.Pnp2564 (dl)
open Found.Pnp2565 (setT cd ND Dep set_ne set_eq beq_ne' xorL cd_xorL)

theorem le_cases : forall j n : Nat, j ≤ n -> j = n \/ j < n
  | 0, 0, _ => Or.inl rfl
  | 0, _ + 1, _ => Or.inr (Nat.zero_lt_succ _)
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, n + 1, h => match le_cases j n (Nat.le_of_succ_le_succ h) with
    | Or.inl e => Or.inl (congrArg Nat.succ e)
    | Or.inr l => Or.inr (Nat.succ_lt_succ l)

/-- Weight of the first m inputs. -/
def wt (y : Nat -> Bool) (m : Nat) : Nat := sw (fun _ => 1) y m

theorem wt_set (x : Nat -> Bool) (j : Nat) (hx : x j = false) : forall m : Nat, j < m -> wt (setT x j) m = wt x m + 1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    show sw (fun _ => 1) (setT x j) m + cond (setT x j m) 1 0 = sw (fun _ => 1) x m + cond (x m) 1 0 + 1
    cases le_cases j m (Nat.le_of_lt_succ h) with
    | inl e =>
      rw [<- e, set_eq, hx,
        sw_congr (fun _ => 1) (setT x j) x j (fun k hk => set_ne x j k (fun q => Nat.lt_irrefl j (by rw [q] at hk; exact hk)))]
      rfl
    | inr l =>
      have ih := wt_set x j hx m l
      have e2 : setT x j m = x m := set_ne x j m (fun q => Nat.lt_irrefl j (by rw [q] at l; exact l))
      rw [e2]
      have ih' : sw (fun _ => 1) (setT x j) m = sw (fun _ => 1) x m + 1 := ih
      rw [ih']
      cases x m <;> rfl

/-- The prefix point: the first w inputs true. -/
def pre (w : Nat) (i : Nat) : Bool := Nat.blt i w

theorem wt_all (w : Nat) : forall m : Nat, m ≤ w -> wt (pre w) m = m
  | 0, _ => rfl
  | m + 1, h => by
    show sw (fun _ => 1) (pre w) m + cond (Nat.blt m w) 1 0 = m + 1
    have ih : sw (fun _ => 1) (pre w) m = m := wt_all w m (Nat.le_trans (Nat.le_add_right m 1) h)
    rw [ih, show Nat.blt m w = true from Nat.ble_eq_true_of_le h]
    rfl

theorem blt_false (m w : Nat) (h : w ≤ m) : Nat.blt m w = false := by
  cases hb : Nat.blt m w with
  | false => rfl
  | true => exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true hb) h) (Nat.not_succ_le_self m)

theorem wt_pre (w : Nat) : forall m : Nat, w ≤ m -> wt (pre w) m = w
  | 0, h => by cases h; rfl
  | m + 1, h => by
    show sw (fun _ => 1) (pre w) m + cond (Nat.blt m w) 1 0 = w
    cases le_cases w (m + 1) h with
    | inl e =>
      have h1 : sw (fun _ => 1) (pre w) m = m := wt_all w m (by rw [e]; exact Nat.le_add_right m 1)
      rw [h1, show Nat.blt m w = true from Nat.ble_eq_true_of_le (by rw [e]; exact Nat.le_refl _), e]
      rfl
    | inr l =>
      have h1 : sw (fun _ => 1) (pre w) m = w := wt_pre w m (Nat.le_of_lt_succ l)
      rw [h1, blt_false m w (Nat.le_of_lt_succ l)]
      rfl

def rng (w : Nat) : Nat -> List Nat
  | 0 => []
  | k + 1 => w :: rng (w + 1) k

theorem len_rng : forall (w k : Nat), (rng w k).length = k
  | _, 0 => rfl
  | w, k + 1 => congrArg Nat.succ (len_rng (w + 1) k)

theorem mem_rng : forall (w k i : Nat), List.Mem i (rng w k) -> w ≤ i /\ i < w + k
  | _, 0, _, h => nomatch h
  | w, k + 1, i, h => by
    cases h with
    | head => exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.succ_le_succ (Nat.le_add_right _ _))⟩
    | tail _ h' =>
      have q := mem_rng (w + 1) k i h'
      exact ⟨Nat.le_trans (Nat.le_add_right w 1) q.1, by rw [Nat.add_right_comm, Nat.add_assoc] at q; exact q.2⟩

theorem nd_rng : forall (w k : Nat), ND (rng w k)
  | _, 0 => trivial
  | w, k + 1 => ⟨fun h => Nat.not_succ_le_self w (mem_rng (w + 1) k w h).1, nd_rng (w + 1) k⟩

/-- The cube derivative of a symmetric function along fresh directions is the weight difference. -/
theorem cd_sym (F : Nat -> Bool) (m : Nat) (C : (Nat -> Bool) -> Bool) (hC : forall y, C y = F (wt y m)) :
    forall (L : List Nat) (x : Nat -> Bool), ND L -> (forall j, List.Mem j L -> j < m /\ x j = false) ->
    cd L C x = dl L.length F (wt x m)
  | [], x, _, _ => hC x
  | j :: L, x, hnd, h => by
    show xor (cd L C x) (cd L C (setT x j)) = xor (dl L.length F (wt x m)) (dl L.length F (wt x m + 1))
    have hj := h j (List.Mem.head _)
    rw [cd_sym F m C hC L x hnd.2 (fun i hi => h i (List.Mem.tail _ hi)),
      cd_sym F m C hC L (setT x j) hnd.2 (fun i hi => ⟨(h i (List.Mem.tail _ hi)).1, by
        rw [set_ne x j i (fun e => hnd.1 (by rw [<- e]; exact hi))]
        exact (h i (List.Mem.tail _ hi)).2⟩),
      wt_set x j hj.2 m hj.1]

/-- **D3b**: an XOR of functions of at most d variables equal to F (weight) has vanishing (d+1)-th difference. -/
theorem dl_of_xor (F : Nat -> Bool) (m d : Nat) (Ts : List ((Nat -> Bool) -> Bool))
    (hT : forall T, List.Mem T Ts -> exists K, K.length ≤ d /\ Dep K T)
    (hF : forall y, xorL Ts y = F (wt y m)) (w : Nat) (hw : w + (d + 1) ≤ m) : dl (d + 1) F w = false := by
  have hwm : w ≤ m := Nat.le_trans (Nat.le_add_right w _) hw
  have e := cd_sym F m (xorL Ts) hF (rng w (d + 1)) (pre w) (nd_rng w (d + 1)) (fun j hj =>
    ⟨Nat.lt_of_lt_of_le (mem_rng w (d + 1) j hj).2 hw, blt_false j w (mem_rng w (d + 1) j hj).1⟩)
  rw [len_rng, wt_pre w m hwm] at e
  rw [<- e]
  exact cd_xorL d (rng w (d + 1)) (nd_rng w (d + 1)) (by rw [len_rng]; exact Nat.lt_succ_self d) Ts hT (pre w)

/-- **A short-term XOR equal to a period-3 symmetric function makes it constant.** -/
theorem short_xor_const (F : Nat -> Bool) (m d a j : Nat) (Ts : List ((Nat -> Bool) -> Bool))
    (hT : forall T, List.Mem T Ts -> exists K, K.length ≤ d /\ Dep K T)
    (hF : forall y, xorL Ts y = F (wt y m)) (h3 : forall w, w + 3 ≤ m -> F (w + 3) = F w)
    (hk : 2 ^ a = j + (d + 1)) (hm : 2 ^ a + 2 ≤ m) (w : Nat) (hw : w ≤ m) : F w = F 0 :=
  Found.Pnp2564.const_of_dl F m (d + 1) a j hk h3 (dl_of_xor F m d Ts hT hF) hm w hw

end Found.Pnp2566

#print axioms Found.Pnp2566.le_cases
#print axioms Found.Pnp2566.wt_set
#print axioms Found.Pnp2566.wt_all
#print axioms Found.Pnp2566.blt_false
#print axioms Found.Pnp2566.wt_pre
#print axioms Found.Pnp2566.len_rng
#print axioms Found.Pnp2566.mem_rng
#print axioms Found.Pnp2566.nd_rng
#print axioms Found.Pnp2566.cd_sym
#print axioms Found.Pnp2566.dl_of_xor
#print axioms Found.Pnp2566.short_xor_const
