/-
  T330 piece 2436. found/Pnp2436 -- restricting an ACC0 family for LF to the composed function (item (iv), step (b)).

  restr: if LF is in InAccD with code-length polynomial e (formulas fA n for each length n), then for every t >= 1, k and
  table tab with |tab| = 2^t there is an ACC0 formula G that computes Fam (tabF tab) t k on every assignment and has at
  most 3 * pe e (h + t^k) leaves, h = |unC t ++ unC k ++ tab|. G substitutes into the length-(h + t^k) formula the
  header bits as constants (andG [] / orG []), the bits of xs as the variables 0 .. t^k - 1, and false beyond.
  Substitution by formulas with at most one leaf does not add leaves (lv_sub).
    * cst, subN, ble_false, asg_app_lt, asg_app_ge, asg_ge, xsF, xsF_len, xsF_asg, sig, sig_val, lv_sub, lvL_sub,
      bassoc, restr.
  CIC dependence: none.
-/
import found.Pnp2435
import found.Pnp2379
import lib.acc.AccCompose

namespace Found.Pnp2436

set_option autoImplicit false

open Found.Pnp815 (AF AFL evA allA anyA)
open Found.Pnp191 (asg)
open Found.Pnp2435 (Fam tabF LF)

def cst : Bool -> AF
  | true => .andG .nil
  | false => .orG .nil

theorem ev_cst (x : Nat -> Bool) : forall b, evA x (cst b) = b
  | true => rfl
  | false => rfl

def subN : Nat -> Nat -> Nat
  | i, 0 => i
  | i, h + 1 => subN (Nat.pred i) h

theorem subN_add (c : Nat) : forall h, subN (c + h) h = c
  | 0 => rfl
  | h + 1 => subN_add c h

theorem ble_false : forall a b : Nat, Nat.ble a b = false -> b < a
  | 0, _, h => by cases h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_false a b h)

theorem asg_app_lt : forall (a b : List Bool) (i : Nat), i < a.length -> asg (a ++ b) i = asg a i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: a, b, i + 1, h => asg_app_lt a b i (Nat.lt_of_succ_lt_succ h)

theorem asg_app_ge : forall (a b : List Bool) (j : Nat), asg (a ++ b) (j + a.length) = asg b j
  | [], _, _ => rfl
  | _ :: a, b, j => asg_app_ge a b j

theorem asg_ge : forall (l : List Bool) (i : Nat), l.length <= i -> asg l i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => asg_ge l i (Nat.le_of_succ_le_succ h)

def xsF (x : Nat -> Bool) : Nat -> Nat -> List Bool
  | _, 0 => []
  | s, m + 1 => x s :: xsF x (s + 1) m

theorem xsF_len (x : Nat -> Bool) : forall s m, (xsF x s m).length = m
  | _, 0 => rfl
  | s, m + 1 => congrArg (· + 1) (xsF_len x (s + 1) m)

theorem xsF_asg (x : Nat -> Bool) : forall s m j, j < m -> asg (xsF x s m) j = x (s + j)
  | _, 0, j, h => absurd h (Nat.not_lt_zero j)
  | _, _ + 1, 0, _ => rfl
  | s, m + 1, j + 1, h => by
    show asg (xsF x (s + 1) m) j = x (s + (j + 1))
    rw [xsF_asg x (s + 1) m j (Nat.lt_of_succ_lt_succ h), Nat.add_assoc, Nat.add_comm 1 j]

def sig (hdr : List Bool) (N : Nat) (i : Nat) : AF :=
  match Nat.ble (i + 1) hdr.length with
  | true => cst (asg hdr i)
  | false => match Nat.ble (i + 1) (hdr.length + N) with
    | true => .var (subN i hdr.length)
    | false => cst false

theorem sig_val (hdr : List Bool) (N : Nat) (x : Nat -> Bool) (i : Nat) :
    evA x (sig hdr N i) = asg (hdr ++ xsF x 0 N) i := by
  cases h1 : Nat.ble (i + 1) hdr.length with
  | true =>
    show evA x (match Nat.ble (i + 1) hdr.length with
      | true => cst (asg hdr i)
      | false => match Nat.ble (i + 1) (hdr.length + N) with
        | true => .var (subN i hdr.length)
        | false => cst false) = _
    rw [h1, ev_cst, asg_app_lt hdr _ i (Found.Pnp2367.ble_le _ _ h1)]
  | false =>
    have hge : hdr.length <= i := Nat.le_of_lt_succ (ble_false _ _ h1)
    obtain ⟨c, hc⟩ := Found.Pnp2413.le_split _ _ hge
    cases h2 : Nat.ble (i + 1) (hdr.length + N) with
    | true =>
      show evA x (match Nat.ble (i + 1) hdr.length with
        | true => cst (asg hdr i)
        | false => match Nat.ble (i + 1) (hdr.length + N) with
          | true => .var (subN i hdr.length)
          | false => cst false) = _
      rw [h1, h2]
      show x (subN i hdr.length) = _
      have hlt : c < N := by
        have a := Found.Pnp2367.ble_le _ _ h2
        rw [hc, Nat.add_comm hdr.length N] at a
        exact Nat.lt_of_add_lt_add_right a
      rw [hc, subN_add, asg_app_ge, xsF_asg x 0 N c hlt, Nat.zero_add]
    | false =>
      show evA x (match Nat.ble (i + 1) hdr.length with
        | true => cst (asg hdr i)
        | false => match Nat.ble (i + 1) (hdr.length + N) with
          | true => .var (subN i hdr.length)
          | false => cst false) = _
      rw [h1, h2, ev_cst]
      refine (asg_ge _ i ?_).symm
      rw [Found.Pnp2398.len_appG, xsF_len]
      exact Nat.le_of_lt_succ (ble_false _ _ h2)

mutual
theorem lv_sub (σ : Nat -> AF) (hs : forall i, LibAccRestrict.lvA (σ i) <= 1) :
    forall f : AF, LibAccRestrict.lvA (LibAccCompose.substA σ f) <= LibAccRestrict.lvA f
  | .var i => hs i
  | .neg f => lv_sub σ hs f
  | .andG l => lvL_sub σ hs l
  | .orG l => lvL_sub σ hs l
  | .modG _ l => lvL_sub σ hs l
theorem lvL_sub (σ : Nat -> AF) (hs : forall i, LibAccRestrict.lvA (σ i) <= 1) :
    forall l : AFL, LibAccRestrict.lvL (LibAccCompose.substL σ l) <= LibAccRestrict.lvL l
  | .nil => Nat.le_refl 0
  | .cons f l => Nat.add_le_add (lv_sub σ hs f) (lvL_sub σ hs l)
end

theorem lv_sig (hdr : List Bool) (N i : Nat) : LibAccRestrict.lvA (sig hdr N i) <= 1 := by
  show LibAccRestrict.lvA (match Nat.ble (i + 1) hdr.length with
    | true => cst (asg hdr i)
    | false => match Nat.ble (i + 1) (hdr.length + N) with
      | true => .var (subN i hdr.length)
      | false => cst false) <= 1
  cases Nat.ble (i + 1) hdr.length with
  | true =>
    cases asg hdr i with
    | true => exact Nat.zero_le 1
    | false => exact Nat.zero_le 1
  | false =>
    cases Nat.ble (i + 1) (hdr.length + N) with
    | true => exact Nat.le_refl 1
    | false => exact Nat.zero_le 1

theorem bassoc : forall (a b c : List Bool), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (bassoc a b c)

theorem restr (e : Found.Pnp3.PE) (fA : Nat -> AF) (hA : forall n, (Found.Pnp821.encA (fA n) []).length <= Found.Pnp3.pe e n)
    (hv : forall n (y : List Bool), y.length = n -> evA (asg y) (fA n) = LF y)
    (t k : Nat) (tab : List Bool) (h1 : 1 <= t) (ht : tab.length = 2 ^ t) :
    Exists fun G : AF => LibAccRestrict.lvA G <=
      3 * Found.Pnp3.pe e ((Found.Pnp238.unC t ++ (Found.Pnp238.unC k ++ tab)).length + t ^ k) /\
      forall x, evA x G = Fam (tabF tab) t k x := by
  let hdr := Found.Pnp238.unC t ++ (Found.Pnp238.unC k ++ tab)
  let n := hdr.length + t ^ k
  refine ⟨LibAccCompose.substA (sig hdr (t ^ k)) (fA n), ?_, fun x => ?_⟩
  · refine Nat.le_trans (lv_sub _ (lv_sig hdr (t ^ k)) (fA n)) ?_
    refine Nat.le_trans ?_ (Nat.le_trans (Found.Pnp2379.sz_lv_fan_enc (fA n)) (Nat.mul_le_mul_left 3 (hA n)))
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  · rw [LibAccCompose.ev_sub]
    rw [LibAccCompose.ev_congr _ (asg (hdr ++ xsF x 0 (t ^ k))) (fun i => sig_val hdr (t ^ k) x i) (fA n)]
    have hl : (hdr ++ xsF x 0 (t ^ k)).length = n := by
      rw [Found.Pnp2398.len_appG, xsF_len]
    rw [hv n _ hl]
    have e1 : hdr ++ xsF x 0 (t ^ k) =
        Found.Pnp238.unC t ++ (Found.Pnp238.unC k ++ (tab ++ xsF x 0 (t ^ k))) := by
      show (Found.Pnp238.unC t ++ (Found.Pnp238.unC k ++ tab)) ++ xsF x 0 (t ^ k) = _
      rw [bassoc, bassoc]
    rw [e1, Found.Pnp2435.lf_val t k tab _ h1 ht (xsF_len x 0 (t ^ k))]
    refine Found.Pnp2435.fam_congr _ t k _ _ (fun i hi => ?_)
    rw [xsF_asg x 0 (t ^ k) i hi, Nat.zero_add]

end Found.Pnp2436

#print axioms Found.Pnp2436.ev_cst
#print axioms Found.Pnp2436.subN_add
#print axioms Found.Pnp2436.ble_false
#print axioms Found.Pnp2436.asg_app_lt
#print axioms Found.Pnp2436.asg_app_ge
#print axioms Found.Pnp2436.asg_ge
#print axioms Found.Pnp2436.xsF_len
#print axioms Found.Pnp2436.xsF_asg
#print axioms Found.Pnp2436.sig_val
#print axioms Found.Pnp2436.lv_sub
#print axioms Found.Pnp2436.lvL_sub
#print axioms Found.Pnp2436.lv_sig
#print axioms Found.Pnp2436.bassoc
#print axioms Found.Pnp2436.restr
