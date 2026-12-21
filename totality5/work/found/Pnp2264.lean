/-
  T330 piece 2264. found/Pnp2264 -- nested sums over blocks of field points as one sum over a flat list.

  tkR n / drR n take and drop the first n entries of a list. A sum over els^(b + a) splits as an outer sum
  over the first a entries and an inner sum over the last b (tsum_split). So one block of the oracle
  verifier (weight and random point in els^m, direction in els^F; Pnp2257.blk) is a single sum over flat
  lists of length (F + m) + m, read back by slicing (blk_flat). This is the shape the bit decoding of
  Pnp2259-2260 counts.
    * tkR, drR, tkR_app, drR_app, len_tkR, len_tk, len_dr, app_tk_dr, tsum_split, blk_flat.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2263

namespace Found.Pnp2264

set_option autoImplicit false

open Found.Pnp2228 (sumN sumN_congr)
open Found.Pnp2239 (tsum)
open Found.Pnp2257 (tsum_eq_len blk)

variable {R : Type}

def tkR : Nat -> List R -> List R
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: tkR n l

def drR : Nat -> List R -> List R
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => drR n l

theorem tkR_app (w : List R) : forall u : List R, tkR u.length (u ++ w) = u
  | [] => rfl
  | a :: u => congrArg (List.cons a) (tkR_app w u)

theorem drR_app (w : List R) : forall u : List R, drR u.length (u ++ w) = w
  | [] => rfl
  | _ :: u => drR_app w u

theorem len_tkR : forall (n : Nat) (l : List R), l.length = n + 0 -> (tkR n l).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => Nat.noConfusion h
  | n + 1, _ :: l, h => congrArg Nat.succ (len_tkR n l (Nat.succ.inj h))

/-- Taking a prefix of a list of length at least n gives length n. -/
theorem len_tk (n : Nat) : forall (k : Nat) (l : List R), l.length = n + k -> (tkR n l).length = n := by
  intro k
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro l h
    cases l with
    | nil =>
      have h' : 0 = (n + k) + 1 := by rw [Nat.add_right_comm] at h; exact h
      exact Nat.noConfusion h'
    | cons a l =>
      have h' : l.length = n + k := by
        have e : l.length + 1 = (n + k) + 1 := by rw [Nat.add_right_comm] at h; exact h
        exact Nat.succ.inj e
      exact congrArg Nat.succ (ih l h')

theorem len_dr (n : Nat) : forall (k : Nat) (l : List R), l.length = n + k -> (drR n l).length = k := by
  intro k
  induction n with
  | zero => intro l h; rw [Nat.zero_add] at h; exact h
  | succ n ih =>
    intro l h
    cases l with
    | nil =>
      have h' : 0 = (n + k) + 1 := by rw [Nat.add_right_comm] at h; exact h
      exact Nat.noConfusion h'
    | cons a l =>
      have h' : l.length = n + k := by
        have e : l.length + 1 = (n + k) + 1 := by rw [Nat.add_right_comm] at h; exact h
        exact Nat.succ.inj e
      exact ih l h'

theorem app_tk_dr : forall (n : Nat) (l : List R), tkR n l ++ drR n l = l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, a :: l => congrArg (List.cons a) (app_tk_dr n l)

/-- A sum over els^(b + a) is an outer sum over the first a entries and an inner sum over the last b. -/
theorem tsum_split (els : List R) (b : Nat) : forall (a : Nat) (G : List R -> Nat),
    tsum els (b + a) G = tsum els a (fun u => tsum els b (fun v => G (u ++ v)))
  | 0, _ => rfl
  | a + 1, G => by
    show sumN (fun x => tsum els (b + a) (fun xs => G (x :: xs))) els =
      sumN (fun x => tsum els a (fun u => tsum els b (fun v => G ((x :: u) ++ v)))) els
    exact sumN_congr _ _ (fun x => tsum_split els b a (fun xs => G (x :: xs))) els

/-- One block as one sum over flat lists of length (F + m) + m. -/
theorem blk_flat (els : List R) (m F : Nat) (f : List R -> List R -> List R -> Nat) :
    blk els m F f = tsum els ((F + m) + m) (fun v => f (tkR m v) (tkR m (drR m v)) (drR m (drR m v))) := by
  rw [tsum_split els (F + m) m]
  show tsum els m (fun b => tsum els m (fun r => tsum els F (fun h => f b r h))) = _
  refine tsum_eq_len els m _ _ (fun b hb => ?_)
  rw [tsum_split els F m]
  refine tsum_eq_len els m _ _ (fun r hr => tsum_eq_len els F _ _ (fun h _ => ?_))
  show f b r h = f (tkR m (b ++ (r ++ h))) (tkR m (drR m (b ++ (r ++ h)))) (drR m (drR m (b ++ (r ++ h))))
  have e1 : tkR m (b ++ (r ++ h)) = b := by rw [<- hb]; exact tkR_app _ b
  have e2 : drR m (b ++ (r ++ h)) = r ++ h := by rw [<- hb]; exact drR_app _ b
  have e3 : tkR m (r ++ h) = r := by rw [<- hr]; exact tkR_app _ r
  have e4 : drR m (r ++ h) = h := by rw [<- hr]; exact drR_app _ r
  rw [e1, e2, e3, e4]

end Found.Pnp2264

#print axioms Found.Pnp2264.tkR
#print axioms Found.Pnp2264.drR
#print axioms Found.Pnp2264.tkR_app
#print axioms Found.Pnp2264.drR_app
#print axioms Found.Pnp2264.len_tkR
#print axioms Found.Pnp2264.len_tk
#print axioms Found.Pnp2264.len_dr
#print axioms Found.Pnp2264.app_tk_dr
#print axioms Found.Pnp2264.tsum_split
#print axioms Found.Pnp2264.blk_flat
