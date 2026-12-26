/-
  lib/acc/AccTop6W.lean — T46 shared library, P vs NP cell 5' (round 660). **Bounded gate-sharing degree is
  impossible for depth-2 MOD_6 circuits computing the second count bit.** Two positions are adjacent when some bottom
  gate has both in its support. If the supports have no repeated positions and every position below n is adjacent
  to at most d positions below n, then n <= 9 (d + 1) (share_deg). Greedy independent set (AccGreedyInd) plus
  AccTop6C.circ_ten on the mask of the independent set.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6C
import lib.acc.AccGreedyInd
namespace LibAccTop6W
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6G (getB)
open LibAccTop6C (fm ce topsum Gate circ_ten)
open LibAccGreedyInd (cntA flt indep len_flt mem_flt cntA_flt le_add_l2)
open LibMod (md)

/-- Position u occurs in the support S. -/
def inS (u : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | e :: S => Nat.beq e.1 u || inS u S

/-- Some gate of C has both u and v in its support. -/
def sh : List Gate → Nat → Nat → Bool
  | [], _, _ => false
  | g :: C, u, v => (inS u g.1 && inS v g.1) || sh C u v

theorem andc (a b : Bool) : (a && b) = (b && a) := by cases a <;> cases b <;> rfl

theorem sh_symm : ∀ (C : List Gate) (u v : Nat), sh C u v = sh C v u
  | [], _, _ => rfl
  | g :: C, u, v => by
    show ((inS u g.1 && inS v g.1) || sh C u v) = ((inS v g.1 && inS u g.1) || sh C v u)
    rw [andc, sh_symm C u v]

theorem sh_of : ∀ (C : List Gate) (g : Gate) (u v : Nat), g ∈ C → inS u g.1 = true → inS v g.1 = true → sh C u v = true
  | [], _, _, _, h, _, _ => nomatch h
  | g' :: C, g, u, v, hg, hu, hv => by
    show ((inS u g'.1 && inS v g'.1) || sh C u v) = true
    cases hg with
    | head => rw [hu, hv]; rfl
    | tail _ h2 => rw [sh_of C g u v h2 hu hv]; cases (inS u g'.1 && inS v g'.1) <;> rfl

theorem inS_of_mem (u : Nat) : ∀ (S : List (Nat × Nat)) (e : Nat × Nat), e ∈ S → e.1 = u → inS u S = true
  | [], _, h, _ => nomatch h
  | e' :: S, e, h, he => by
    show (Nat.beq e'.1 u || inS u S) = true
    cases h with
    | head => rw [he, LibMod.beq_self]; rfl
    | tail _ h2 => rw [inS_of_mem u S e h2 he]; cases Nat.beq e'.1 u <;> rfl

/-- No repeated positions in a support. -/
def ndS : List (Nat × Nat) → Prop
  | [] => True
  | e :: S => inS e.1 S = false ∧ ndS S

/-- Nodup lists of positions. -/
def nd : List Nat → Prop
  | [] => True
  | v :: L => (∀ u, u ∈ L → u ≠ v) ∧ nd L

/-- Set position v to true. -/
def setT : List Bool → Nat → List Bool
  | [], _ => []
  | _ :: m, 0 => true :: m
  | b :: m, v + 1 => b :: setT m v

theorem setT_len : ∀ (m : List Bool) (v : Nat), (setT m v).length = m.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: m, v + 1 => by show (setT m v).length + 1 = m.length + 1; rw [setT_len m v]

theorem cnt_setT : ∀ (m : List Bool) (v : Nat), v < m.length → getB m v = false → cnt (setT m v) = cnt m + 1
  | [], v, h, _ => absurd h (Nat.not_lt_zero v)
  | b :: m, 0, _, hb => by
    have e : b = false := hb
    rw [e]; show 1 + cnt m = (0 + cnt m) + 1; rw [Nat.zero_add, Nat.add_comm]
  | b :: m, v + 1, h, hb => by
    show cond b 1 0 + cnt (setT m v) = cond b 1 0 + cnt m + 1
    rw [cnt_setT m v (Nat.lt_of_succ_lt_succ h) hb, Nat.add_assoc]

theorem getB_setT_ne : ∀ (m : List Bool) (v p : Nat), p ≠ v → getB (setT m v) p = getB m p
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, h => absurd rfl h
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: m, v + 1, p + 1, h => getB_setT_ne m v p (fun e => h (congrArg (· + 1) e))

theorem getB_setT_t (m : List Bool) (v p : Nat) (h : getB (setT m v) p = true) : getB m p = true ∨ p = v := by
  cases Nat.decEq p v with
  | isTrue e => exact Or.inr e
  | isFalse ne => rw [getB_setT_ne m v p ne] at h; exact Or.inl h

def zeros : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zeros n

theorem zeros_len : ∀ n, (zeros n).length = n
  | 0 => rfl
  | n + 1 => by show (zeros n).length + 1 = n + 1; rw [zeros_len n]

theorem getB_zeros : ∀ (n p : Nat), getB (zeros n) p = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, p + 1 => getB_zeros n p

theorem cnt_zeros : ∀ n, cnt (zeros n) = 0
  | 0 => rfl
  | n + 1 => by show 0 + cnt (zeros n) = 0; rw [cnt_zeros n]

def mask (n : Nat) : List Nat → List Bool
  | [] => zeros n
  | v :: I => setT (mask n I) v

theorem mask_len (n : Nat) : ∀ I, (mask n I).length = n
  | [] => zeros_len n
  | v :: I => by show (setT (mask n I) v).length = n; rw [setT_len, mask_len n I]

theorem mask_mem (n : Nat) : ∀ (I : List Nat) (p : Nat), getB (mask n I) p = true → p ∈ I
  | [], p, h => by
    have e := getB_zeros n p
    have h' : getB (zeros n) p = true := h
    rw [e] at h'; exact Bool.noConfusion h'
  | v :: I, p, h => by
    cases getB_setT_t (mask n I) v p h with
    | inl h2 => exact List.Mem.tail _ (mask_mem n I p h2)
    | inr e => rw [e]; exact List.Mem.head _

theorem mask_cnt (n : Nat) : ∀ I : List Nat, nd I → (∀ v, v ∈ I → v < n) → cnt (mask n I) = I.length
  | [], _, _ => cnt_zeros n
  | v :: I, hnd, hv => by
    show cnt (setT (mask n I) v) = I.length + 1
    have hf : getB (mask n I) v = false := by
      cases hb : getB (mask n I) v with
      | false => rfl
      | true => exact absurd rfl (hnd.1 v (mask_mem n I v hb))
    rw [cnt_setT _ v (by rw [mask_len]; exact hv v (List.Mem.head _)) hf,
      mask_cnt n I hnd.2 (fun u hu => hv u (List.Mem.tail _ hu))]

theorem indep_pair (adj : Nat → Nat → Bool) : ∀ (I : List Nat) (a b : Nat), indep adj I → a ∈ I → b ∈ I → a ≠ b →
    adj a b = false ∨ adj b a = false
  | [], _, _, _, h, _, _ => nomatch h
  | v :: I, a, b, hi, ha, hb, hab => by
    cases ha with
    | head =>
      cases hb with
      | head => exact absurd rfl hab
      | tail _ hb2 => exact Or.inl (hi.1 b hb2)
    | tail _ ha2 =>
      cases hb with
      | head => exact Or.inr (hi.1 a ha2)
      | tail _ hb2 => exact indep_pair adj I a b hi.2 ha2 hb2 hab

theorem ce_zero (m : List Bool) : ∀ S : List (Nat × Nat), (∀ e, e ∈ S → getB m e.1 = false) → ce m S = 0
  | [], _ => rfl
  | e :: S, h => by
    show cond (getB m e.1) 1 0 + ce m S = 0
    rw [h e (List.Mem.head _), ce_zero m S (fun e' he' => h e' (List.Mem.tail _ he'))]; rfl

/-- A support meets an independent set at most once. -/
theorem ce_le (m : List Bool) (I : List Nat) (hm : ∀ p, getB m p = true → p ∈ I) :
    ∀ (S T : List (Nat × Nat)), ndS S → (∀ u, inS u S = true → inS u T = true) →
      (∀ a b, a ∈ I → b ∈ I → a ≠ b → inS a T = true → inS b T = true → False) → ce m S ≤ 1
  | [], _, _, _, _ => Nat.zero_le _
  | e :: S, T, hnd, hsub, hT => by
    have hsubS : ∀ u, inS u S = true → inS u T = true := fun u hu => hsub u (by
      show (Nat.beq e.1 u || inS u S) = true; rw [hu]; cases Nat.beq e.1 u <;> rfl)
    cases hme : getB m e.1 with
    | false =>
      show cond (getB m e.1) 1 0 + ce m S ≤ 1
      rw [hme]; show 0 + ce m S ≤ 1; rw [Nat.zero_add]
      exact ce_le m I hm S T hnd.2 hsubS hT
    | true =>
      show cond (getB m e.1) 1 0 + ce m S ≤ 1
      rw [hme, ce_zero m S (fun e' he' => by
        cases hb : getB m e'.1 with
        | false => rfl
        | true =>
          exfalso
          have hne : e'.1 ≠ e.1 := fun eq => by
            have := inS_of_mem e.1 S e' he' eq
            rw [hnd.1] at this; exact Bool.noConfusion this
          exact hT e'.1 e.1 (hm _ hb) (hm _ hme) hne (hsubS _ (inS_of_mem _ S e' he' rfl))
            (hsub _ (by show (Nat.beq e.1 e.1 || inS e.1 S) = true; rw [LibMod.beq_self]; rfl)))]
      exact Nat.le_refl _

theorem nd_flt (adj : Nat → Nat → Bool) (v : Nat) : ∀ L : List Nat, nd L → nd (flt adj v L)
  | [], _ => trivial
  | u :: L, h => by
    cases hu : adj v u with
    | true =>
      have e : flt adj v (u :: L) = flt adj v L := by show cond (adj v u) _ _ = _; rw [hu]; rfl
      rw [e]; exact nd_flt adj v L h.2
    | false =>
      have e : flt adj v (u :: L) = u :: flt adj v L := by show cond (adj v u) _ _ = _; rw [hu]; rfl
      rw [e]
      exact ⟨fun w hw => h.1 w (mem_flt adj v L w hw).1, nd_flt adj v L h.2⟩

/-- Greedy with a nodup output. -/
theorem greedy_nd (adj : Nat → Nat → Bool) (d : Nat) : ∀ (fuel : Nat) (L : List Nat), L.length ≤ fuel → nd L →
    (∀ v, v ∈ L → cntA adj v L ≤ d) →
    ∃ I : List Nat, (∀ v, v ∈ I → v ∈ L) ∧ indep adj I ∧ nd I ∧ L.length ≤ (d + 1) * I.length
  | _, [], _, _, _ => ⟨[], (fun _ h => nomatch h), trivial, trivial, Nat.zero_le _⟩
  | 0, _ :: _, hf, _, _ => absurd hf (Nat.not_succ_le_zero _)
  | fuel + 1, v :: T, hf, hnd, hd => by
    have hT : ∀ w, w ∈ T → w ∈ v :: T := fun w h => List.Mem.tail _ h
    have hlen := len_flt adj v T
    have hdv : cntA adj v T ≤ d := Nat.le_trans (le_add_l2 _ _) (hd v (List.Mem.head _))
    have hf' : (flt adj v T).length ≤ fuel := by
      have h1 : (flt adj v T).length ≤ T.length := by rw [← hlen]; exact Nat.le_add_right _ _
      exact Nat.le_trans h1 (Nat.le_of_succ_le_succ hf)
    have hd' : ∀ w, w ∈ flt adj v T → cntA adj w (flt adj v T) ≤ d := by
      intro w hw
      have hwT := (mem_flt adj v T w hw).1
      exact Nat.le_trans (cntA_flt adj v w T) (Nat.le_trans (le_add_l2 _ _) (hd w (hT w hwT)))
    obtain ⟨I, hI, hind, hndI, hle⟩ := greedy_nd adj d fuel (flt adj v T) hf' (nd_flt adj v T hnd.2) hd'
    refine ⟨v :: I, ?_, ⟨fun u hu => (mem_flt adj v T u (hI u hu)).2, hind⟩,
      ⟨fun u hu => hnd.1 u (mem_flt adj v T u (hI u hu)).1, hndI⟩, ?_⟩
    · intro w hw
      cases hw with
      | head => exact List.Mem.head _
      | tail _ h2 => exact hT w (mem_flt adj v T w (hI w h2)).1
    · show T.length + 1 ≤ (d + 1) * (I.length + 1)
      rw [← hlen, Nat.mul_succ, Nat.add_assoc]
      exact Nat.add_le_add hle (Nat.succ_le_succ hdv)

def rng : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rng n

theorem rng_lt : ∀ (n v : Nat), v ∈ rng n → v < n
  | 0, _, h => nomatch h
  | n + 1, v, h => by
    cases h with
    | head => exact Nat.lt_succ_self n
    | tail _ h2 => exact Nat.lt_succ_of_lt (rng_lt n v h2)

theorem rng_nd : ∀ n, nd (rng n)
  | 0 => trivial
  | n + 1 => ⟨fun u hu e => by rw [e] at hu; exact Nat.lt_irrefl n (rng_lt n n hu), rng_nd n⟩

theorem rng_len : ∀ n, (rng n).length = n
  | 0 => rfl
  | n + 1 => by show (rng n).length + 1 = n + 1; rw [rng_len n]

/-- **Bounded gate-sharing degree: n <= 9 (d + 1).** -/
theorem share_deg (n d : Nat) (C : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x C)) = bit1 (cnt x))
    (hS : ∀ g, g ∈ C → ndS g.1)
    (hdeg : ∀ v, v < n → cntA (sh C) v (rng n) ≤ d) : n ≤ 9 * (d + 1) := by
  obtain ⟨I, hI, hind, hndI, hle⟩ := greedy_nd (sh C) d n (rng n) (by rw [rng_len]; exact Nat.le_refl n) (rng_nd n)
    (fun v hv => hdeg v (rng_lt n v hv))
  have hIlt : ∀ v, v ∈ I → v < n := fun v hv => rng_lt n v (hI v hv)
  have hpw : ∀ a b, a ∈ I → b ∈ I → a ≠ b → ∀ g, g ∈ C → inS a g.1 = true → inS b g.1 = true → False := by
    intro a b ha hb hab g hg hia hib
    cases indep_pair (sh C) I a b hind ha hb hab with
    | inl h1 => rw [sh_of C g a b hg hia hib] at h1; exact Bool.noConfusion h1
    | inr h1 => rw [sh_of C g b a hg hib hia] at h1; exact Bool.noConfusion h1
  have hce : ∀ g, g ∈ C → ce (mask n I) g.1 ≤ 1 := fun g hg =>
    ce_le (mask n I) I (mask_mem n I) g.1 g.1 (hS g hg)
      (fun _ hu => hu) (fun a b ha hb hab hia hib => hpw a b ha hb hab g hg hia hib)
  have h10 := circ_ten n C h hC (mask n I) (mask_len n I) hce
  rw [mask_cnt n I hndI hIlt] at h10
  rw [rng_len] at hle
  rw [Nat.mul_comm 9 (d + 1)]
  exact Nat.le_trans hle (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (show I.length < 9 + 1 from h10)))

end LibAccTop6W

#print axioms LibAccTop6W.inS
#print axioms LibAccTop6W.sh
#print axioms LibAccTop6W.andc
#print axioms LibAccTop6W.sh_symm
#print axioms LibAccTop6W.sh_of
#print axioms LibAccTop6W.inS_of_mem
#print axioms LibAccTop6W.ndS
#print axioms LibAccTop6W.nd
#print axioms LibAccTop6W.setT
#print axioms LibAccTop6W.setT_len
#print axioms LibAccTop6W.cnt_setT
#print axioms LibAccTop6W.getB_setT_ne
#print axioms LibAccTop6W.getB_setT_t
#print axioms LibAccTop6W.zeros
#print axioms LibAccTop6W.zeros_len
#print axioms LibAccTop6W.getB_zeros
#print axioms LibAccTop6W.cnt_zeros
#print axioms LibAccTop6W.mask
#print axioms LibAccTop6W.mask_len
#print axioms LibAccTop6W.mask_mem
#print axioms LibAccTop6W.mask_cnt
#print axioms LibAccTop6W.indep_pair
#print axioms LibAccTop6W.ce_zero
#print axioms LibAccTop6W.ce_le
#print axioms LibAccTop6W.nd_flt
#print axioms LibAccTop6W.greedy_nd
#print axioms LibAccTop6W.rng
#print axioms LibAccTop6W.rng_lt
#print axioms LibAccTop6W.rng_nd
#print axioms LibAccTop6W.rng_len
#print axioms LibAccTop6W.share_deg
