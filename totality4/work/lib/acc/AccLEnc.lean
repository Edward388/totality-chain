/-
  lib/acc/AccLEnc.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: length of the L′ input encoding
  (window 5, 2026-12-19 23:22 and 23:28 PST). dblP, trP are copies of Found.Pnp4.dbl and Found.Pnp23.tr; itemP s :=
  dblP s ++ [true, true]; natI k := itemP (trP k) (unary); listI l := natI |l| ++ natI of each entry; tabI T :=
  natI |T| ++ listI of each row; preI t N ta tm i0 i1 q g K A bs is the prefix of window 5 with g the code of the
  formula. Lengths: |itemP s| = 2|s| + 2, |natI k| = 2k + 2 (len_itemP, len_natI); entries ≤ B give
  |listI l| ≤ (|l| + 1)(2B + 2) and |tabI T| ≤ (R + 1)(R + 1)(2B + 2) for |T| ≤ R, rows of length ≤ R (len_listI,
  len_tabI); for tables over N elements, i0, i1 ≤ N, |A| ≤ N and entries of A ≤ N, the prefix length is at most
  (2t+2) + (2N+2) + 2(N+1)(N+1)(2N+2) + 2(2N+2) + (2q+2) + (2|g|+2) + (2K+2) + (N+1)(2N+2) + (2|bs|+2) (len_preI).
    dblP, trP, itemP, natI, catN, listI, catT, tabI, preI, len_dblP, len_trP, len_itemP, len_natI, len_catN, len_listI,
    len_catT, len_tabI, len_preI
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLBridge

namespace LibAccLEnc
open LibAccEncW

def dblP : List Bool → List Bool
  | [] => []
  | b :: l => false :: b :: dblP l

def trP : Nat → List Bool
  | 0 => []
  | n + 1 => true :: trP n

def itemP (s : List Bool) : List Bool := dblP s ++ [true, true]

def natI (k : Nat) : List Bool := itemP (trP k)

def catN : List Nat → List Bool
  | [] => []
  | a :: l => natI a ++ catN l

def listI (l : List Nat) : List Bool := natI l.length ++ catN l

def catT : List (List Nat) → List Bool
  | [] => []
  | r :: T => listI r ++ catT T

def tabI (T : List (List Nat)) : List Bool := natI T.length ++ catT T

def preI (t N : Nat) (ta tm : List (List Nat)) (i0 i1 q : Nat) (g : List Bool) (K : Nat) (A : List Nat)
    (bs : List Bool) : List Bool :=
  natI t ++ natI N ++ tabI ta ++ tabI tm ++ natI i0 ++ natI i1 ++ natI q ++ itemP g ++ natI K ++ listI A ++ itemP bs

theorem len_dblP : ∀ s : List Bool, (dblP s).length = 2 * s.length
  | [] => rfl
  | _ :: s => by
    show (dblP s).length + 1 + 1 = 2 * (s.length + 1)
    rw [len_dblP s]; generalize s.length = l; lib_nat

theorem len_trP : ∀ n : Nat, (trP n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_trP n)

theorem len_itemP (s : List Bool) : (itemP s).length = 2 * s.length + 2 := by
  unfold itemP; rw [len_app, len_dblP]; rfl

theorem len_natI (k : Nat) : (natI k).length = 2 * k + 2 := by
  unfold natI; rw [len_itemP, len_trP]

theorem len_catN (B : Nat) : ∀ l : List Nat, (∀ a, a ∈ l → a ≤ B) → (catN l).length ≤ l.length * (2 * B + 2)
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    show (natI a ++ catN l).length ≤ (l.length + 1) * (2 * B + 2)
    rw [len_app, len_natI]
    have e : (l.length + 1) * (2 * B + 2) = (2 * B + 2) + l.length * (2 * B + 2) := by
      generalize l.length = n; generalize 2 * B + 2 = X; lib_nat
    rw [e]
    have ha : 2 * a + 2 ≤ 2 * B + 2 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) (h a (List.Mem.head l))) 2
    exact Nat.add_le_add ha (len_catN B l (fun b hb => h b (List.Mem.tail a hb)))

theorem len_listI (B : Nat) (l : List Nat) (hB : l.length ≤ B) (h : ∀ a, a ∈ l → a ≤ B) :
    (listI l).length ≤ (l.length + 1) * (2 * B + 2) := by
  unfold listI
  rw [len_app, len_natI]
  have e : (l.length + 1) * (2 * B + 2) = (2 * B + 2) + l.length * (2 * B + 2) := by
    generalize l.length = n; generalize 2 * B + 2 = X; lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) hB) 2) (len_catN B l h)

theorem len_catT (B R : Nat) (hR : R ≤ B) : ∀ T : List (List Nat), (∀ r, r ∈ T → r.length ≤ R ∧ ∀ a, a ∈ r → a ≤ B) →
    (catT T).length ≤ T.length * ((R + 1) * (2 * B + 2))
  | [], _ => Nat.zero_le _
  | r :: T, h => by
    show (listI r ++ catT T).length ≤ (T.length + 1) * ((R + 1) * (2 * B + 2))
    rw [len_app]
    have e : (T.length + 1) * ((R + 1) * (2 * B + 2)) = (R + 1) * (2 * B + 2) + T.length * ((R + 1) * (2 * B + 2)) := by
      generalize T.length = n; generalize (R + 1) * (2 * B + 2) = X; lib_nat
    rw [e]
    have hr := h r (List.Mem.head T)
    have h1 : (listI r).length ≤ (r.length + 1) * (2 * B + 2) := len_listI B r (Nat.le_trans hr.1 hR) hr.2
    have h2 : (r.length + 1) * (2 * B + 2) ≤ (R + 1) * (2 * B + 2) :=
      Nat.mul_le_mul (Nat.succ_le_succ hr.1) (Nat.le_refl _)
    exact Nat.add_le_add (Nat.le_trans h1 h2) (len_catT B R hR T (fun r' hr' => h r' (List.Mem.tail r hr')))

theorem len_tabI (B R : Nat) (hR : R ≤ B) (T : List (List Nat)) (hT : T.length ≤ R)
    (h : ∀ r, r ∈ T → r.length ≤ R ∧ ∀ a, a ∈ r → a ≤ B) :
    (tabI T).length ≤ (R + 1) * ((R + 1) * (2 * B + 2)) := by
  unfold tabI
  rw [len_app, len_natI]
  have e : (R + 1) * ((R + 1) * (2 * B + 2)) = (R + 1) * (2 * B + 2) + R * ((R + 1) * (2 * B + 2)) := by
    generalize (R + 1) * (2 * B + 2) = X; lib_nat
  rw [e]
  have h1 : 2 * T.length + 2 ≤ (R + 1) * (2 * B + 2) := by
    have e2 : (R + 1) * (2 * B + 2) = 2 * R + 2 + (R + 1) * (2 * B) := by lib_nat
    rw [e2]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) hT) 2) (Nat.le_add_right _ _)
  exact Nat.add_le_add h1 (Nat.le_trans (len_catT B R hR T h) (Nat.mul_le_mul hT (Nat.le_refl _)))

/-- **Length of the L′ prefix.** -/
theorem len_preI (t N : Nat) (ta tm : List (List Nat)) (i0 i1 q : Nat) (g : List Bool) (K : Nat) (A : List Nat)
    (bs : List Bool)
    (hta : ta.length ≤ N) (hra : ∀ r, r ∈ ta → r.length ≤ N ∧ ∀ a, a ∈ r → a ≤ N)
    (htm : tm.length ≤ N) (hrm : ∀ r, r ∈ tm → r.length ≤ N ∧ ∀ a, a ∈ r → a ≤ N)
    (h0 : i0 ≤ N) (h1 : i1 ≤ N) (hA : A.length ≤ N) (hAe : ∀ a, a ∈ A → a ≤ N) :
    (preI t N ta tm i0 i1 q g K A bs).length ≤
      (2 * t + 2) + (2 * N + 2) + 2 * ((N + 1) * ((N + 1) * (2 * N + 2))) + 2 * (2 * N + 2) + (2 * q + 2) +
        (2 * g.length + 2) + (2 * K + 2) + (N + 1) * (2 * N + 2) + (2 * bs.length + 2) := by
  unfold preI
  simp only [len_app, len_natI, len_itemP]
  have ha := len_tabI N N (Nat.le_refl N) ta hta hra
  have hm := len_tabI N N (Nat.le_refl N) tm htm hrm
  have hl := Nat.le_trans (len_listI N A hA hAe) (Nat.mul_le_mul (Nat.succ_le_succ hA) (Nat.le_refl (2 * N + 2)))
  have hi0 : 2 * i0 + 2 ≤ 2 * N + 2 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) h0) 2
  have hi1 : 2 * i1 + 2 ≤ 2 * N + 2 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) h1) 2
  generalize (tabI ta).length = a at ha ⊢
  generalize (tabI tm).length = b at hm ⊢
  generalize (listI A).length = c at hl ⊢
  generalize (N + 1) * ((N + 1) * (2 * N + 2)) = X at ha hm ⊢
  generalize (N + 1) * (2 * N + 2) = Y at hl ⊢
  have e : 2 * X = X + X := by lib_nat
  have e2 : 2 * (2 * N + 2) = (2 * N + 2) + (2 * N + 2) := by lib_nat
  rw [e, e2]
  generalize 2 * i0 + 2 = v0 at hi0 ⊢; generalize 2 * i1 + 2 = v1 at hi1 ⊢
  generalize 2 * t + 2 = u1; generalize 2 * N + 2 = u2 at hi0 hi1 ⊢; generalize 2 * q + 2 = u3
  generalize 2 * g.length + 2 = u4; generalize 2 * K + 2 = u5; generalize 2 * bs.length + 2 = u6
  have e3 : u1 + u2 + a + b + v0 + v1 + u3 + u4 + u5 + c + u6 = (u1 + u2 + u3 + u4 + u5 + u6) + ((a + b) + (v0 + v1) + c) := by
    lib_nat
  have e4 : u1 + u2 + (X + X) + (u2 + u2) + u3 + u4 + u5 + Y + u6 = (u1 + u2 + u3 + u4 + u5 + u6) + ((X + X) + (u2 + u2) + Y) := by
    lib_nat
  rw [e3, e4]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hm) (Nat.add_le_add hi0 hi1)) hl) _

end LibAccLEnc

#print axioms LibAccLEnc.len_dblP
#print axioms LibAccLEnc.len_trP
#print axioms LibAccLEnc.len_itemP
#print axioms LibAccLEnc.len_natI
#print axioms LibAccLEnc.len_catN
#print axioms LibAccLEnc.len_listI
#print axioms LibAccLEnc.len_catT
#print axioms LibAccLEnc.len_tabI
#print axioms LibAccLEnc.len_preI
