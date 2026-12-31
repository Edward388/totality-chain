/-
  lib/PrimCount.lean — T46 shared library, cycle 217: 𝔽_p has exactly φ(p − 1) primitive roots.

    ordB x N           whether the order is exactly N, as a Bool (ordB_iff: N > 0 ⇒ ordB = true ↔ IsOrd)
    memB, filt_len_eq  filtering distinct lists with the same elements gives equal lengths
    prim_count         p = 2m+3 prime ⇒ #{x ≠ 0 : ord x = p − 1} = φ(p − 1)
  (g a primitive root: each nonzero element is g^j (j < p−1) exactly once, and g^j is a primitive root iff gcd(j, p−1) = 1.)
  Lean 4 core only, no axioms.
-/
import lib.FpPrimRoot
import lib.DLog
import lib.GenCount
import lib.EulerPhi
import lib.RangeB
import lib.PrattPrime

namespace LibPrimCount
open DetChain LibSemi LibPoly LibDist LibMod LibEulerCrit LibOrd LibZp LibRangeB LibBoolNat LibFastGcd LibPhi LibTern2 LibEulerPhi

section general
variable {A : Type} [DecidableEq A]
set_option linter.unusedSectionVars false

def memB (x : A) : List A → Bool
  | [] => false
  | a :: l => decide (x = a) || memB x l

theorem mem_of_memB {x : A} : ∀ {l : List A}, memB x l = true → x ∈ l
  | a :: l, h => by
    revert h
    show (decide (x = a) || memB x l) = true → x ∈ a :: l
    cases hd : decide (x = a)
    · intro h; exact List.Mem.tail a (mem_of_memB h)
    · intro _; rw [of_decide_eq_true hd]; exact List.Mem.head _

theorem not_mem_of_memB {x : A} : ∀ {l : List A}, memB x l = false → x ∉ l
  | [], _ => fun h => nomatch h
  | a :: l, h => by
    revert h
    show (decide (x = a) || memB x l) = false → x ∉ a :: l
    cases hd : decide (x = a)
    · intro h hx
      cases hx with
      | head => exact absurd rfl (of_decide_eq_false hd)
      | tail _ h' => exact not_mem_of_memB h h'
    · intro h; exact Bool.noConfusion h

/-- Same length, Dist, l ⊆ m ⇒ m ⊆ l. -/
theorem sub_of_len {l m : List A} (hl : Dist l) (hlm : ∀ x, x ∈ l → x ∈ m) (hlen : m.length ≤ l.length) :
    ∀ x, x ∈ m → x ∈ l := fun x hx => by
  cases h : memB x l
  · have hn := not_mem_of_memB h
    have := sub_len (x :: l) m ⟨fun b hb e => hn (e ▸ hb), hl⟩
      (fun y hy => by cases hy with | head => exact hx | tail _ h' => exact hlm y h')
    exact absurd (Nat.le_trans this hlen) (Nat.not_succ_le_self _)
  · exact mem_of_memB h

theorem filt_len_eq (p : A → Bool) {l m : List A} (hl : Dist l) (hm : Dist m)
    (hlm : ∀ x, x ∈ l → x ∈ m) (hml : ∀ x, x ∈ m → x ∈ l) : (filt p l).length = (filt p m).length :=
  Nat.le_antisymm
    (sub_len _ _ (dist_filt p hl) (fun x hx => have ⟨h1, h2⟩ := mem_filt hx; filt_mem (hlm x h1) h2))
    (sub_len _ _ (dist_filt p hm) (fun x hx => have ⟨h1, h2⟩ := mem_filt hx; filt_mem (hml x h1) h2))

theorem filt_map {B : Type} (p : A → Bool) (f : B → A) : ∀ l : List B, filt p (l.map f) = (filt (fun y => p (f y)) l).map f
  | [] => rfl
  | a :: l => by
    show cond (p (f a)) (f a :: filt p (l.map f)) (filt p (l.map f)) = (cond (p (f a)) (a :: filt _ l) (filt _ l)).map f
    rw [filt_map p f l]; cases p (f a) <;> rfl

theorem len_map_eq {B : Type} (f : B → A) : ∀ l : List B, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by show (l.map f).length + 1 = l.length + 1; rw [len_map_eq f l]

theorem len_dn : ∀ n, (dn n).length = n
  | 0 => rfl
  | n + 1 => by show (dn n).length + 1 = n + 1; rw [len_dn n]

end general

variable (m : Nat)

def ordB (x : ZN (k m)) (N : Nat) : Bool :=
  decide (LibRing.pw (znR (k m)) x N = (znR (k m)).one) &&
    allR (fun i => Nat.beq i 0 || !decide (LibRing.pw (znR (k m)) x i = (znR (k m)).one)) N

theorem ordB_iff {x : ZN (k m)} {N : Nat} (hN : 0 < N) :
    ordB m x N = true ↔ IsOrd (LibSum.toSemi (znR (k m))) x N := by
  constructor
  · intro h
    unfold ordB at h
    cases hd : decide (LibRing.pw (znR (k m)) x N = (znR (k m)).one)
    · rw [hd] at h; exact Bool.noConfusion h
    · rw [hd] at h
      refine ⟨hN, by rw [pw_eq]; exact of_decide_eq_true hd, fun j hj hjN e => ?_⟩
      have hA := allR_spec _ N h j hjN
      rw [ne_beq (fun e' => by rw [e'] at hj; exact Nat.lt_irrefl 0 hj)] at hA
      rw [pw_eq] at e
      have e' : LibRing.pw (znR (k m)) x j = (znR (k m)).one := e
      revert hA
      show (!decide (LibRing.pw (znR (k m)) x j = (znR (k m)).one)) = true → False
      rw [decide_eq_true e']; intro h'; exact Bool.noConfusion h'
  · intro ⟨_, h1, h2⟩
    unfold ordB
    rw [pw_eq] at h1
    have h1' : LibRing.pw (znR (k m)) x N = (znR (k m)).one := h1
    rw [decide_eq_true h1']
    show allR _ N = true
    apply allR_of; intro i hi
    cases hb : Nat.beq i 0
    · have hi0 : 0 < i := Nat.pos_of_ne_zero (beq_ne hb)
      have hne := h2 i hi0 hi
      rw [pw_eq] at hne
      have hne' : LibRing.pw (znR (k m)) x i ≠ (znR (k m)).one := hne
      show (false || !decide (LibRing.pw (znR (k m)) x i = (znR (k m)).one)) = true
      rw [decide_eq_false hne']; rfl
    · rfl

variable (hp : Prime1 (k m))
include hp

theorem pw_ne_zero {g : ZN (k m)} (hg : g ≠ (znR (k m)).zero) : ∀ j, LibRing.pw (znR (k m)) g j ≠ (znR (k m)).zero
  | 0 => LibCubicCrit.one_ne_zero' m
  | j + 1 => fun e => by
    cases zp_noZD (k m) hp _ _ e with
    | inl h => exact pw_ne_zero hg j h
    | inr h => exact hg h

/-- **The number of primitive roots is φ(p − 1).** -/
theorem prim_count : (filt (fun x => ordB m x (k m)) (LibFpPrimRoot.unitsZ m)).length = phi (k m) := by
  obtain ⟨g, hg0, hgo⟩ := LibFpPrimRoot.prim_root_Fp m hp
  have hN : 0 < k m := Nat.succ_le_succ (Nat.zero_le _)
  have hN2 : 2 ≤ k m := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  let L := (dn (k m)).map (fun j => LibRing.pw (znR (k m)) g j)
  have hdU : Dist (LibFpPrimRoot.unitsZ m) := dist_filt _ (LibFFInst.dist_allZN m)
  have hLd : Dist L := dist_map _ _ (dist_dn _) (fun i j hi hj e =>
    LibDLog.pw_inj (znR (k m)) (zp_noZD (k m) hp) hg0 hgo (lt_of_mem_dn hi) (lt_of_mem_dn hj) e)
  have hLU : ∀ x, x ∈ L → x ∈ LibFpPrimRoot.unitsZ m := fun x hx => by
    obtain ⟨j, _, rfl⟩ := mem_map' hx
    exact LibFpPrimRoot.mem_unitsZ m (pw_ne_zero m hp hg0 j)
  have hlen : (LibFpPrimRoot.unitsZ m).length ≤ L.length := by
    rw [LibFpPrimRoot.len_unitsZ, len_map_eq, len_dn]; exact Nat.le_refl _
  have hUL := sub_of_len hLd hLU hlen
  rw [← filt_len_eq _ hLd hdU hLU hUL, filt_map, len_map_eq, len_filt_dn]
  rw [← LibGenCount.gen_count hN2]
  apply sR_ext; intro j
  show cond (ordB m (LibRing.pw (znR (k m)) g j) (k m)) 1 0 = cond (Nat.beq (fgcd j (k m)) 1) 1 0
  have hiff := ordB_iff m (x := LibRing.pw (znR (k m)) g j) hN
  cases hb : Nat.beq (fgcd j (k m)) 1
  · cases ho : ordB m (LibRing.pw (znR (k m)) g j) (k m)
    · rfl
    · exfalso
      have h1 := hiff.1 ho
      rw [← pw_eq] at h1
      exact beq_ne hb (LibGenCount.coprime_of_gen _ hgo h1)
  · have h1 := LibOrdPow.gen_of_coprime _ hgo (beq_eq hb)
    rw [pw_eq] at h1
    rw [hiff.2 h1]

end LibPrimCount

#print axioms LibPrimCount.ordB_iff
#print axioms LibPrimCount.prim_count

#print axioms LibPrimCount.mem_of_memB
#print axioms LibPrimCount.not_mem_of_memB
#print axioms LibPrimCount.sub_of_len
#print axioms LibPrimCount.filt_len_eq
#print axioms LibPrimCount.filt_map
#print axioms LibPrimCount.len_map_eq
#print axioms LibPrimCount.len_dn
#print axioms LibPrimCount.pw_ne_zero
