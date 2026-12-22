/-
  T330 piece 2591. found/Pnp2591 -- H67 path (i), piece K2a: counting words with many marked letters.
  Oliveira-Pich-Santhanam 2018 (hm.pdf, Lemma 23 / Claim 24; original checked) bound the number of n-tuples of
  circuits whose majority is wrong at a point. Here, abstractly: R is a list of letters, m marks some of them
  (w marked, r = |R| letters), words R k lists all r^k words of length k (len_words), and bigC m R k h counts the
  words with at least h marked letters. Then bigC * r^h <= 2^k * w^h * r^k (big_bound); proof by induction on k
  using bigC (k+1) (h+1) = w * bigC k h + (r - w) * bigC k (h+1) (big_step).
    * wcnt, pre, extW, words, countB, countB_app, countB_pre, countB_congr, countB_true, len_app', len_pre, len_extW,
      len_words, bigC, ucnt, wu, ble_succ, ble_zero_add, big_ext, big_step, big_zero, idS, idT, big_bound.
  CIC dependence: none.
-/
import found.Pnp2590
namespace Found.Pnp2591
set_option autoImplicit false

section
variable {A : Type}

def wcnt (m : A -> Bool) : List A -> Nat
  | [] => 0
  | g :: T => cond (m g) 1 0 + wcnt m T

def pre (g : A) : List (List A) -> List (List A)
  | [] => []
  | T :: W => (g :: T) :: pre g W

def extW : List A -> List (List A) -> List (List A)
  | [], _ => []
  | g :: R, W => pre g W ++ extW R W

def words (R : List A) : Nat -> List (List A)
  | 0 => [[]]
  | k + 1 => extW R (words R k)

def countB (p : List A -> Bool) : List (List A) -> Nat
  | [] => 0
  | T :: W => cond (p T) 1 0 + countB p W

theorem countB_app (p : List A -> Bool) : forall W V : List (List A), countB p (W ++ V) = countB p W + countB p V
  | [], V => (Nat.zero_add _).symm
  | T :: W, V => by
    show cond (p T) 1 0 + countB p (W ++ V) = cond (p T) 1 0 + countB p W + countB p V
    rw [countB_app p W V]; lib_nat

theorem countB_pre (p : List A -> Bool) (g : A) : forall W : List (List A), countB p (pre g W) = countB (fun T => p (g :: T)) W
  | [] => rfl
  | T :: W => by
    show cond (p (g :: T)) 1 0 + countB p (pre g W) = cond (p (g :: T)) 1 0 + countB (fun T => p (g :: T)) W
    rw [countB_pre p g W]

theorem countB_congr (p q : List A -> Bool) (h : forall T, p T = q T) : forall W : List (List A), countB p W = countB q W
  | [] => rfl
  | T :: W => by
    show cond (p T) 1 0 + countB p W = cond (q T) 1 0 + countB q W
    rw [h T, countB_congr p q h W]

theorem countB_true : forall W : List (List A), countB (fun _ => true) W = W.length
  | [] => rfl
  | _ :: W => by
    show 1 + countB (fun _ => true) W = W.length + 1
    rw [countB_true W, Nat.add_comm]

theorem len_app' : forall l1 l2 : List (List A), (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add _).symm
  | _ :: l1, l2 => by
    show (l1 ++ l2).length + 1 = l1.length + 1 + l2.length
    rw [len_app' l1 l2]; lib_nat

theorem len_pre (g : A) : forall W : List (List A), (pre g W).length = W.length
  | [] => rfl
  | _ :: W => by show (pre g W).length + 1 = W.length + 1; rw [len_pre g W]

theorem len_extW (W : List (List A)) : forall R : List A, (extW R W).length = R.length * W.length
  | [] => (Nat.zero_mul _).symm
  | g :: R => by
    show (pre g W ++ extW R W).length = (R.length + 1) * W.length
    rw [len_app', len_pre, len_extW W R]; lib_nat

theorem len_words (R : List A) : forall k, (words R k).length = R.length ^ k
  | 0 => rfl
  | k + 1 => by
    show (extW R (words R k)).length = R.length ^ (k + 1)
    rw [len_extW, len_words R k, Nat.pow_succ, Nat.mul_comm]

def bigC (m : A -> Bool) (R : List A) (k h : Nat) : Nat := countB (fun T => Nat.ble h (wcnt m T)) (words R k)

def ucnt (m : A -> Bool) : List A -> Nat
  | [] => 0
  | g :: R => cond (m g) 0 1 + ucnt m R

theorem wu (m : A -> Bool) : forall R : List A, wcnt m R + ucnt m R = R.length
  | [] => rfl
  | g :: R => by
    show cond (m g) 1 0 + wcnt m R + (cond (m g) 0 1 + ucnt m R) = R.length + 1
    have e := wu m R
    cases m g with
    | true => show 1 + wcnt m R + (0 + ucnt m R) = R.length + 1; rw [<- e]; lib_nat
    | false => show 0 + wcnt m R + (1 + ucnt m R) = R.length + 1; rw [<- e]; lib_nat

theorem ble_succ (h v : Nat) : Nat.ble (h + 1) (1 + v) = Nat.ble h v := by
  rw [Nat.add_comm 1 v]; rfl

theorem ble_zero_add (h v : Nat) : Nat.ble (h + 1) (0 + v) = Nat.ble (h + 1) v := by rw [Nat.zero_add]

theorem big_ext (m : A -> Bool) (h : Nat) (W : List (List A)) : forall R : List A,
    countB (fun T => Nat.ble (h + 1) (wcnt m T)) (extW R W) =
      wcnt m R * countB (fun T => Nat.ble h (wcnt m T)) W + ucnt m R * countB (fun T => Nat.ble (h + 1) (wcnt m T)) W
  | [] => by show 0 = 0 * _ + 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
  | g :: R => by
    show countB _ (pre g W ++ extW R W) = (cond (m g) 1 0 + wcnt m R) * _ + (cond (m g) 0 1 + ucnt m R) * _
    rw [countB_app, countB_pre, big_ext m h W R]
    cases hg : m g with
    | true =>
      rw [countB_congr (fun T => Nat.ble (h + 1) (wcnt m (g :: T))) (fun T => Nat.ble h (wcnt m T)) (fun T => by
        show Nat.ble (h + 1) (cond (m g) 1 0 + wcnt m T) = _
        rw [hg]; exact ble_succ h (wcnt m T)) W]
      generalize countB (fun T => Nat.ble h (wcnt m T)) W = X
      generalize countB (fun T => Nat.ble (h + 1) (wcnt m T)) W = Y
      show X + (wcnt m R * X + ucnt m R * Y) = (1 + wcnt m R) * X + (0 + ucnt m R) * Y
      lib_nat
    | false =>
      rw [countB_congr (fun T => Nat.ble (h + 1) (wcnt m (g :: T))) (fun T => Nat.ble (h + 1) (wcnt m T)) (fun T => by
        show Nat.ble (h + 1) (cond (m g) 1 0 + wcnt m T) = _
        rw [hg]; exact ble_zero_add h (wcnt m T)) W]
      generalize countB (fun T => Nat.ble h (wcnt m T)) W = X
      generalize countB (fun T => Nat.ble (h + 1) (wcnt m T)) W = Y
      show Y + (wcnt m R * X + ucnt m R * Y) = (0 + wcnt m R) * X + (1 + ucnt m R) * Y
      lib_nat

theorem big_step (m : A -> Bool) (R : List A) (k h : Nat) :
    bigC m R (k + 1) (h + 1) = wcnt m R * bigC m R k h + ucnt m R * bigC m R k (h + 1) :=
  big_ext m h (words R k) R

theorem big_zero (m : A -> Bool) (R : List A) (k : Nat) : bigC m R k 0 = R.length ^ k := by
  show countB (fun T => Nat.ble 0 (wcnt m T)) (words R k) = _
  rw [countB_congr (fun T => Nat.ble 0 (wcnt m T)) (fun _ => true) (fun T => rfl), countB_true, len_words]

theorem idS (X Y w u r P : Nat) : (w * X + u * Y) * (P * r) = w * r * (X * P) + u * (Y * (P * r)) := by lib_nat
theorem idT (w r Tk Wh Rk : Nat) : w * r * (Tk * Wh * Rk) + r * (Tk * (Wh * w) * Rk) = Tk * 2 * (Wh * w) * (Rk * r) := by
  lib_nat

/-- **Words with at least h marked letters: bigC * r^h <= 2^k * w^h * r^k.** -/
theorem big_bound (m : A -> Bool) (R : List A) : forall k h : Nat,
    bigC m R k h * R.length ^ h ≤ 2 ^ k * wcnt m R ^ h * R.length ^ k
  | 0, 0 => Nat.le_refl _
  | 0, h + 1 => by
    show countB (fun T => Nat.ble (h + 1) (wcnt m T)) [[]] * _ ≤ _
    show (cond (Nat.ble (h + 1) 0) 1 0 + 0) * _ ≤ _
    rw [show Nat.ble (h + 1) 0 = false from rfl]
    show 0 * _ ≤ _
    rw [Nat.zero_mul]; exact Nat.zero_le _
  | k + 1, 0 => by
    rw [big_zero]
    show R.length ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 1 * R.length ^ (k + 1)
    rw [Nat.mul_one, Nat.mul_one]
    exact Nat.le_mul_of_pos_left _ (Found.Pnp2581.pow_pos' 2 (Nat.succ_le_succ (Nat.zero_le 1)) (k + 1))
  | k + 1, h + 1 => by
    rw [big_step]
    have i1 := big_bound m R k h
    have i2 := big_bound m R k (h + 1)
    have hu : ucnt m R ≤ R.length := by rw [<- wu m R]; exact Nat.le_add_left _ _
    generalize bigC m R k h = X at i1 ⊢
    generalize bigC m R k (h + 1) = Y at i2 ⊢
    generalize wcnt m R = w at i1 i2 ⊢
    generalize ucnt m R = u at hu ⊢
    generalize R.length = r at i1 i2 hu ⊢
    rw [Nat.pow_succ r h, Nat.pow_succ w h, Nat.pow_succ 2 k, Nat.pow_succ r k]
    rw [Nat.pow_succ w h, Nat.pow_succ r h] at i2
    generalize r ^ h = P at i1 i2 ⊢
    generalize w ^ h = Wh at i1 i2 ⊢
    generalize 2 ^ k = Tk at i1 i2 ⊢
    generalize r ^ k = Rk at i1 i2 ⊢
    rw [idS X Y w u r P, <- idT w r Tk Wh Rk]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ i1) (Nat.mul_le_mul hu i2)
end

end Found.Pnp2591

#print axioms Found.Pnp2591.countB_app
#print axioms Found.Pnp2591.countB_pre
#print axioms Found.Pnp2591.countB_congr
#print axioms Found.Pnp2591.countB_true
#print axioms Found.Pnp2591.len_app'
#print axioms Found.Pnp2591.len_pre
#print axioms Found.Pnp2591.len_extW
#print axioms Found.Pnp2591.len_words
#print axioms Found.Pnp2591.wu
#print axioms Found.Pnp2591.ble_succ
#print axioms Found.Pnp2591.ble_zero_add
#print axioms Found.Pnp2591.big_ext
#print axioms Found.Pnp2591.big_step
#print axioms Found.Pnp2591.big_zero
#print axioms Found.Pnp2591.idS
#print axioms Found.Pnp2591.idT
#print axioms Found.Pnp2591.big_bound
