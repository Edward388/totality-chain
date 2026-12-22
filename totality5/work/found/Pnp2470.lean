/-
  T330 piece 2470. found/Pnp2470 -- W37 tool (b), step 5: the exponential size bound for bounded AND/OR fan-in.
  Walls avoided: as Pnp2469 (B6/W38, W39, W8); this piece measures how far W40 (large AND/OR fan-in) reaches.
  DL K B d f: f has depth at most d (every gate counts one level), every gate has fan-in at most B, and every AND/OR
  gate has fan-in at most K. Then bnd f <= B^((2K+4)^d) for B >= 2 (bnd_pow). With Pnp2469.cc3_and: a formula of the
  class CF computing AND_n has 2^n <= B^((2K+4)^d) (cc3_size), so with B at most the formula size s,
  s >= 2^(n / (2K+4)^d): exponential for constant depth and AND/OR fan-in, MOD_3 fan-in unbounded.
    * lenC, DL, DLL, pw1, pw_exp, pw_le, pw_base, succ_pw, AllB, sB_le, pB_le, qB_le, ar_neg, ar_mod, ar_and, ar_or,
      pow_add', pow_mul', pow_one', two_le, bnd_pow, all_pow, cc3_size.
  CIC dependence: none.
-/
import found.Pnp2469
import lib.Semi
import found.Owf10
namespace Found.Pnp2470
set_option autoImplicit false
open Found.Pnp2469
open Found.Pnp2468 (andB)
open Found.Pnp815 (evA)

def lenC : CFL -> Nat
  | .nil => 0
  | .cons _ l => lenC l + 1

mutual
/-- Depth at most d, every fan-in at most B, AND/OR fan-in at most K. -/
def DL (K B : Nat) : Nat -> CF -> Prop
  | _, .bot _ => True
  | _, .lit _ _ => True
  | 0, .neg _ => False
  | d + 1, .neg f => DL K B d f
  | 0, .mod3 _ => False
  | d + 1, .mod3 l => lenC l <= B /\ DLL K B d l
  | 0, .and _ => False
  | d + 1, .and l => lenC l <= K /\ DLL K B d l
  | 0, .or _ => False
  | d + 1, .or l => lenC l <= K /\ DLL K B d l
def DLL (K B : Nat) : Nat -> CFL -> Prop
  | _, .nil => True
  | d, .cons f l => DL K B d f /\ DLL K B d l
end

theorem pow_add' (B a : Nat) : forall b : Nat, B ^ (a + b) = B ^ a * B ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show B ^ (a + b) * B = B ^ a * (B ^ b * B)
    rw [pow_add' B a b, Found.Owf10.mul_assoc']

theorem pow_mul' (B a : Nat) : forall b : Nat, B ^ (a * b) = (B ^ a) ^ b
  | 0 => rfl
  | b + 1 => by
    show B ^ (a * b + a) = (B ^ a) ^ b * B ^ a
    rw [pow_add', pow_mul' B a b]

theorem pow_one' (B : Nat) : B ^ 1 = B := Nat.one_mul B

theorem pw1 (B : Nat) (hB : 1 <= B) : forall e : Nat, 1 <= B ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => by rw [Nat.pow_succ]; exact Nat.le_trans (pw1 B hB e) (Nat.le_mul_of_pos_right _ hB)

theorem pw_exp (B : Nat) (hB : 1 <= B) (e : Nat) : forall k : Nat, B ^ e <= B ^ (e + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    show B ^ e <= B ^ (e + k) * B
    exact Nat.le_trans (pw_exp B hB e k) (Nat.le_mul_of_pos_right _ hB)

theorem pw_le (B : Nat) (hB : 1 <= B) (e e' : Nat) (h : e <= e') : B ^ e <= B ^ e' := by
  match Nat.le.dest h with
  | ⟨k, hk⟩ => rw [← hk]; exact pw_exp B hB e k

theorem pw_base : forall (a b e : Nat), a <= b -> a ^ e <= b ^ e
  | _, _, 0, _ => Nat.le_refl 1
  | a, b, e + 1, h => by rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul (pw_base a b e h) h

theorem succ_pw (B : Nat) (hB : 2 <= B) (a e : Nat) (h : a <= B ^ e) : a + 1 <= B ^ (e + 1) := by
  rw [Nat.pow_succ]
  have h1 := pw1 B (Nat.le_trans (Nat.le_succ 1) hB) e
  have h2 : a + 1 <= B ^ e + B ^ e := Nat.add_le_add h h1
  have h3 : B ^ e + B ^ e = B ^ e * 2 := by generalize B ^ e = q; lib_nat
  rw [h3] at h2
  exact Nat.le_trans h2 (Nat.mul_le_mul_left _ hB)

/-- Every formula of the list has bnd at most q. -/
def AllB (q : Nat) : CFL -> Prop
  | .nil => True
  | .cons f l => bnd f <= q /\ AllB q l

theorem sB_le (q : Nat) : forall l : CFL, AllB q l -> sB l <= lenC l * q
  | .nil, _ => Nat.zero_le _
  | .cons f l, h => by
    show bnd f + sB l <= (lenC l + 1) * q
    have e : (lenC l + 1) * q = q + lenC l * q := by generalize lenC l = a; generalize q = b; lib_nat
    rw [e]
    exact Nat.add_le_add h.1 (sB_le q l h.2)

theorem pB_le (q : Nat) : forall l : CFL, AllB q l -> pB l <= q ^ lenC l
  | .nil, _ => Nat.le_refl 1
  | .cons f l, h => by
    show bnd f * pB l <= q ^ (lenC l + 1)
    rw [Nat.pow_succ, Nat.mul_comm (q ^ lenC l)]
    exact Nat.mul_le_mul h.1 (pB_le q l h.2)

theorem qB_le (q : Nat) : forall l : CFL, AllB q l -> qB l <= (q + 1) ^ lenC l
  | .nil, _ => Nat.le_refl 1
  | .cons f l, h => by
    show (bnd f + 1) * qB l <= (q + 1) ^ (lenC l + 1)
    rw [Nat.pow_succ, Nat.mul_comm ((q + 1) ^ lenC l)]
    exact Nat.mul_le_mul (Nat.succ_le_succ h.1) (qB_le q l h.2)

theorem ar_neg (E e : Nat) (hE : 2 <= E) (he : 1 <= e) : e + 1 <= e * E := by
  match Nat.le.dest he, Nat.le.dest hE with
  | ⟨t, ht⟩, ⟨u, hu⟩ =>
    rw [← ht, ← hu]
    have r : (1 + t) * (2 + u) = (1 + t + 1) + (t + u + t * u) := by lib_nat
    rw [r]; exact Nat.le_add_right _ _

theorem ar_mod (K e : Nat) (he : 1 <= e) : e + 1 + (e + 1) <= e * (2 * K + 4) := by
  match Nat.le.dest he with
  | ⟨t, ht⟩ =>
    rw [← ht]
    have r : (1 + t) * (2 * K + 4) = (1 + t + 1 + (1 + t + 1)) + (2 * K + 2 * K * t + 2 * t) := by lib_nat
    rw [r]; exact Nat.le_add_right _ _

theorem ar_and (K e : Nat) : e * K <= e * (2 * K + 4) :=
  Nat.mul_le_mul_left e (Nat.le_trans (Nat.le_add_left K K) (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_refl _)
    (Nat.le_add_right (2 * K) 4)))

theorem ar_or (K e : Nat) (he : 1 <= e) : (e + 1) * K + 1 <= e * (2 * K + 4) := by
  match Nat.le.dest he with
  | ⟨t, ht⟩ =>
    rw [← ht]
    have r : (1 + t) * (2 * K + 4) = ((1 + t + 1) * K + 1) + (K * t + 3 + 4 * t) := by lib_nat
    rw [r]; exact Nat.le_add_right _ _

theorem two_le (B e : Nat) (hB : 2 <= B) (he : 1 <= e) : 2 <= B ^ e := by
  have h := pw_le B (Nat.le_trans (Nat.le_succ 1) hB) 1 e he
  rw [pow_one'] at h
  exact Nat.le_trans hB h

mutual
/-- **bnd f <= B^((2K+4)^d).** -/
theorem bnd_pow (K B : Nat) (hB : 2 <= B) : forall (f : CF) (d : Nat), DL K B d f -> bnd f <= B ^ ((2 * K + 4) ^ d)
  | .bot _, d, _ => two_le B _ hB (pw1 _ (Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_add_left 2 (2 * K))
      (Nat.le_add_right _ 2))) d)
  | .lit _ _, d, _ => two_le B _ hB (pw1 _ (Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_add_left 2 (2 * K))
      (Nat.le_add_right _ 2))) d)
  | .neg f, d + 1, h => by
    have hE : 2 <= 2 * K + 4 := Nat.le_trans (Nat.le_add_left 2 2) (Nat.le_add_left 4 (2 * K))
    have he := pw1 (2 * K + 4) (Nat.le_trans (Nat.le_succ 1) hE) d
    have s := succ_pw B hB _ _ (bnd_pow K B hB f d h)
    rw [Nat.pow_succ]
    exact Nat.le_trans s (pw_le B (Nat.le_trans (Nat.le_succ 1) hB) _ _ (ar_neg _ _ hE he))
  | .mod3 l, d + 1, h => by
    have hE : 1 <= 2 * K + 4 := Nat.le_trans (Nat.le_add_left 1 3) (Nat.le_add_left 4 (2 * K))
    have he := pw1 (2 * K + 4) hE d
    have s1 := sB_le _ l (all_pow K B hB l d h.2)
    have s2 : sB l <= B ^ ((2 * K + 4) ^ d + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (B ^ ((2 * K + 4) ^ d))]
      exact Nat.le_trans s1 (Nat.mul_le_mul_right _ h.1)
    show sB l * sB l <= B ^ ((2 * K + 4) ^ (d + 1))
    rw [Nat.pow_succ]
    refine Nat.le_trans (Nat.mul_le_mul s2 s2) ?_
    rw [← pow_add']
    exact pw_le B (Nat.le_trans (Nat.le_succ 1) hB) _ _ (ar_mod K _ he)
  | .and l, d + 1, h => by
    have s1 := pB_le _ l (all_pow K B hB l d h.2)
    have hq := pw1 B (Nat.le_trans (Nat.le_succ 1) hB) ((2 * K + 4) ^ d)
    have s2 := Nat.le_trans s1 (pw_le _ hq _ _ h.1)
    show pB l <= B ^ ((2 * K + 4) ^ (d + 1))
    rw [← pow_mul'] at s2
    rw [Nat.pow_succ]
    exact Nat.le_trans s2 (pw_le B (Nat.le_trans (Nat.le_succ 1) hB) _ _ (ar_and K _))
  | .or l, d + 1, h => by
    have hE : 1 <= 2 * K + 4 := Nat.le_trans (Nat.le_add_left 1 3) (Nat.le_add_left 4 (2 * K))
    have he := pw1 (2 * K + 4) hE d
    have s1 := qB_le _ l (all_pow K B hB l d h.2)
    have hq : 1 <= B ^ ((2 * K + 4) ^ d) + 1 := Nat.le_add_left 1 _
    have s2 := Nat.le_trans s1 (pw_le _ hq _ _ h.1)
    have s3 := pw_base _ _ K (succ_pw B hB _ _ (Nat.le_refl (B ^ ((2 * K + 4) ^ d))))
    rw [← pow_mul'] at s3
    have s4 := succ_pw B hB _ _ (Nat.le_trans s2 s3)
    show qB l + 1 <= B ^ ((2 * K + 4) ^ (d + 1))
    rw [Nat.pow_succ]
    exact Nat.le_trans s4 (pw_le B (Nat.le_trans (Nat.le_succ 1) hB) _ _ (ar_or K _ he))
theorem all_pow (K B : Nat) (hB : 2 <= B) : forall (l : CFL) (d : Nat), DLL K B d l -> AllB (B ^ ((2 * K + 4) ^ d)) l
  | .nil, _, _ => True.intro
  | .cons f l, d, h => ⟨bnd_pow K B hB f d h.1, all_pow K B hB l d h.2⟩
end

/-- **Exponential size bound**: a CF formula of depth d, fan-in at most B, AND/OR fan-in at most K, variables < n,
  computing AND_n has 2^n <= B^((2K+4)^d). -/
theorem cc3_size (n K B d : Nat) (hB : 2 <= B) (f : CF) (hv : VC n f) (hd : DL K B d f)
    (h : forall x, evA x (toAF f) = andB n x) : 2 ^ n <= B ^ ((2 * K + 4) ^ d) :=
  Nat.le_trans (cc3_and n f hv h) (bnd_pow K B hB f d hd)

end Found.Pnp2470

#print axioms Found.Pnp2470.pow_add'
#print axioms Found.Pnp2470.pow_mul'
#print axioms Found.Pnp2470.pow_one'
#print axioms Found.Pnp2470.pw1
#print axioms Found.Pnp2470.pw_exp
#print axioms Found.Pnp2470.pw_le
#print axioms Found.Pnp2470.pw_base
#print axioms Found.Pnp2470.succ_pw
#print axioms Found.Pnp2470.sB_le
#print axioms Found.Pnp2470.pB_le
#print axioms Found.Pnp2470.qB_le
#print axioms Found.Pnp2470.ar_neg
#print axioms Found.Pnp2470.ar_mod
#print axioms Found.Pnp2470.ar_and
#print axioms Found.Pnp2470.ar_or
#print axioms Found.Pnp2470.two_le
#print axioms Found.Pnp2470.bnd_pow
#print axioms Found.Pnp2470.all_pow
#print axioms Found.Pnp2470.cc3_size
