/-
  lib/CopDivSum.lean — T46 shared library, cycle 312 (G3-2): divisor sums of coprime products.

    prodList L₁ L₂     [a b | a ∈ L₁, b ∈ L₂]
    dist_append        two duplicate-free lists, disjoint ⇒ their concatenation is duplicate-free
    divsum_mul         cop m n, m, n > 0 ⇒ Σ_{d ∣ mn} f(d) = Σ_{d₁ ∣ m} Σ_{d₂ ∣ n} f(d₁ d₂)
  Lean 4 core only, no axioms.
-/
import lib.CopDivisors
import lib.MobiusInv
import lib.EulerFF

namespace LibCopDivSum
open DetChain LibRing LibSum LibSemi LibMod LibFastGcd LibCRTList LibCopDiv LibDivs LibPoly

def bindN (f : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | a :: l => f a ++ bindN f l

def prodList (L₁ L₂ : List Nat) : List Nat := bindN (fun a => L₂.map (fun b => a * b)) L₁

theorem mem_app_or' {x : Nat} : ∀ {l m : List Nat}, x ∈ l ++ m → x ∈ l ∨ x ∈ m
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ h' =>
      cases mem_app_or' h' with
      | inl h1 => exact Or.inl (.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem mem_bindN {f : Nat → List Nat} {x : Nat} : ∀ {l : List Nat}, x ∈ bindN f l → ∃ a, a ∈ l ∧ x ∈ f a
  | [], h => nomatch h
  | a :: l, h => by
    cases mem_app_or' h with
    | inl h1 => exact ⟨a, .head _, h1⟩
    | inr h2 => obtain ⟨b, hb, hx⟩ := mem_bindN h2; exact ⟨b, .tail _ hb, hx⟩

theorem bindN_mem {f : Nat → List Nat} {x a : Nat} : ∀ {l : List Nat}, a ∈ l → x ∈ f a → x ∈ bindN f l
  | [], h, _ => nomatch h
  | b :: l, h, hx => by
    cases h with
    | head => exact LibEulerFF.mem_app_l _ hx
    | tail _ h' => exact LibEulerFF.mem_app_r _ (bindN_mem h' hx)

theorem dist_append : ∀ (l m : List Nat), Dist l → Dist m → (∀ x, x ∈ l → x ∈ m → False) → Dist (l ++ m)
  | [], _, _, hm, _ => hm
  | a :: l, m, ⟨h1, h2⟩, hm, hdis => by
    refine ⟨fun b hb e => ?_, dist_append l m h2 hm (fun x hx hxm => hdis x (.tail _ hx) hxm)⟩
    cases mem_app_or' hb with
    | inl h => exact h1 b h e
    | inr h => rw [e] at h; exact hdis a (.head _) h

variable {R : Type} (K : CRing R)

theorem sum_bindN (F : Nat → R) (f : Nat → List Nat) : ∀ l : List Nat,
    sum (toSemi K) F (bindN f l) = sum (toSemi K) (fun a => sum (toSemi K) F (f a)) l
  | [] => rfl
  | a :: l => by
    show sum (toSemi K) F (f a ++ bindN f l) = K.add _ _
    rw [sum_append, sum_bindN F f l]; rfl

/-- **Divisor sum of a coprime product.** -/
theorem divsum_mul (F : Nat → R) {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hc : cop m n) :
    sum (toSemi K) F (divs (m * n)) = sum (toSemi K) (fun a => sum (toSemi K) (fun b => F (a * b)) (divs n)) (divs m) := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hP : Dist (prodList (divs m) (divs n)) := by
    -- distinctness: a b = a' b' ⇒ a = a' (fgcd ⋯ m), hence b = b'
    have key : ∀ (L : List Nat), (∀ a, a ∈ L → a ∈ divs m) → Dist L → Dist (prodList L (divs n)) := by
      intro L
      induction L with
      | nil => intro _ _; trivial
      | cons a L ih =>
        intro hL ⟨h1, h2⟩
        have ha := mem_divs (hL a (.head _))
        apply dist_append
        · exact LibDist.dist_map (fun b => a * b) (divs n) (LibDivsDist.divs_dist n) (fun x y _ _ e =>
            Nat.eq_of_mul_eq_mul_left ha.1 e)
        · exact ih (fun a' h => hL a' (.tail _ h)) h2
        · intro x hx hx2
          obtain ⟨b, hb, e1⟩ := LibEulerFF.mem_map_inv (fun b => a * b) hx
          obtain ⟨a', ha', hx'⟩ := mem_bindN hx2
          obtain ⟨b', hb', e2⟩ := LibEulerFF.mem_map_inv (fun b => a' * b) hx'
          have ha'd := mem_divs (hL a' (.tail _ ha'))
          have hbd := mem_divs hb
          have hb'd := mem_divs hb'
          have g1 := gcd_prod_left hm hc ha.2 hbd.2 ha.1
          have g2 := gcd_prod_left hm hc ha'd.2 hb'd.2 ha'd.1
          have : a = a' := by
            rw [← g1, ← g2]; show fgcd (a * b) m = fgcd (a' * b') m; rw [show a * b = x from e1, show a' * b' = x from e2]
          exact h1 a' ha' this.symm
    exact key (divs m) (fun a h => h) (LibDivsDist.divs_dist m)
  rw [LibCharOrth.sum_dist_eq K F (divs (m * n)) (prodList (divs m) (divs n)) (LibDivsDist.divs_dist _) hP]
  · unfold prodList
    rw [sum_bindN]
    apply sum_ext (toSemi K); intro a
    exact sum_map (toSemi K) F (fun b => a * b) (divs n)
  · intro x hx
    have hxd := mem_divs hx
    have e := split_dvd hm hn hc hxd.2
    have h1 : fgcd x m ∈ divs m := divs_of hm (fgcd_pos hm) (fgcd_dvd_right x m)
    have h2 : fgcd x n ∈ divs n := divs_of hn (fgcd_pos hn) (fgcd_dvd_right x n)
    rw [e]
    exact bindN_mem h1 (LibFFInst.mem_map_of (fun b => fgcd x m * b) h2)
  · intro x hx
    obtain ⟨a, ha, hx'⟩ := mem_bindN hx
    obtain ⟨b, hb, e⟩ := LibEulerFF.mem_map_inv (fun b => a * b) hx'
    rw [← e]
    have had := mem_divs ha
    have hbd := mem_divs hb
    exact divs_of hmn (Nat.mul_pos had.1 hbd.1) (mul_dvd_mul' had.2 hbd.2)

end LibCopDivSum

#print axioms LibCopDivSum.dist_append
#print axioms LibCopDivSum.divsum_mul

#print axioms LibCopDivSum.mem_app_or'
#print axioms LibCopDivSum.mem_bindN
#print axioms LibCopDivSum.bindN_mem
#print axioms LibCopDivSum.sum_bindN
