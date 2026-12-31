/-
  lib/GaussPhi.lean — T46 shared library, cycle 190: Gauss identity Σ_{d ∣ n} φ(n/d) = n.

    lsum f l           list sum (natural numbers)
    cnt_mem            x ∈ l ⇒ 1 ≤ cnt x l
    one_hot_gcd        1 ≤ k, n > 0 ⇒ cnt (gcd(k, n)) (divs n) = 1
    swap               Σ_{k≤n} cnt (G k) l = Σ_{d ∈ l} Σ_{k≤n} [G k = d]
    gauss_phi          n > 0 ⇒ Σ_{d ∈ divs n} φ(n/d) = n
    test: n = 36
  Lean 4 core only, no axioms.
-/
import lib.GcdCount
import lib.DivSum

namespace LibGaussPhi
open LibMod LibTern2 LibBlock LibFastGcd LibPhi LibBoolNat LibISort LibDivs LibDivsDist LibDivSum LibGcdCount

def lsum (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: l => f a + lsum f l

theorem cnt_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → 1 ≤ cnt x l
  | a :: l, h => by
    show 1 ≤ cond (Nat.beq x a) 1 0 + cnt x l
    cases h with
    | head => rw [LibMod.beq_self]; exact Nat.le_add_right 1 _
    | tail _ h' => exact Nat.le_trans (cnt_mem h') (Nat.le_add_left _ _)

theorem one_hot_gcd {n k : Nat} (hn : 0 < n) : cnt (fgcd k n) (divs n) = 1 :=
  Nat.le_antisymm (divs_cnt n _ n) (cnt_mem (divs_of hn (fgcd_pos hn) (fgcd_dvd_right k n)))

theorem sR_add_fn (f g : Nat → Nat) : ∀ r, sR r (fun i => f i + g i) = sR r f + sR r g
  | 0 => rfl
  | r + 1 => by
    show sR r (fun i => f i + g i) + (f r + g r) = sR r f + f r + (sR r g + g r)
    rw [sR_add_fn f g r]; lib_nat

/-- Interchange of sums. -/
theorem swap (G : Nat → Nat) (r : Nat) : ∀ l : List Nat,
    sR r (fun i => cnt (G i) l) = lsum (fun d => sR r (fun i => cond (Nat.beq (G i) d) 1 0)) l
  | [] => by
    show sR r (fun _ => 0) = 0
    induction r with
    | zero => rfl
    | succ r ih => show sR r (fun _ => 0) + 0 = 0; rw [ih]
  | a :: l => by
    show sR r (fun i => cond (Nat.beq (G i) a) 1 0 + cnt (G i) l) = _ + lsum _ l
    rw [sR_add_fn, swap G r l]

theorem lsum_ext (f g : Nat → Nat) : ∀ l : List Nat, (∀ d, d ∈ l → f d = g d) → lsum f l = lsum g l
  | [], _ => rfl
  | a :: l, h => by
    show f a + lsum f l = g a + lsum g l
    rw [h a (List.Mem.head _), lsum_ext f g l (fun d hd => h d (List.Mem.tail a hd))]

/-- **Gauss: Σ_{d ∣ n} φ(n/d) = n.** -/
theorem gauss_phi {n : Nat} (hn : 0 < n) : lsum (fun d => phi (cof n d)) (divs n) = n := by
  -- n = Σ_{k≤n} 1 = Σ_k cnt (gcd k n) (divs n)
  have h1 : sR n (fun i => cnt (fgcd (i + 1) n) (divs n)) = n := by
    rw [sR_ext _ (fun _ => 1) (fun i => one_hot_gcd hn) n]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => show sR n (fun _ => 1) + 1 = n + 1; rw [ih]
  rw [swap (fun i => fgcd (i + 1) n) n (divs n)] at h1
  refine Eq.trans ?_ h1
  apply lsum_ext; intro d hd
  have ⟨hd1, hdn⟩ := mem_divs hd
  have e := cof_spec hd1 hdn
  have hc := cof_pos hn hd1 hdn
  show phi (cof n d) = sR n (fun i => cond (Nat.beq (fgcd (i + 1) n) d) 1 0)
  rw [← cntD_eq hd1 hc]
  show cntD (d * cof n d) d = cntD n d
  rw [e]

example : lsum (fun d => phi (cof 36 d)) (divs 36) = 36 := by decide

end LibGaussPhi

#print axioms LibGaussPhi.one_hot_gcd
#print axioms LibGaussPhi.swap
#print axioms LibGaussPhi.gauss_phi

#print axioms LibGaussPhi.cnt_mem
#print axioms LibGaussPhi.sR_add_fn
#print axioms LibGaussPhi.lsum_ext
