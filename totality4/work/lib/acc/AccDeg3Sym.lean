/-
  lib/acc/AccDeg3Sym.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 161 (wall W34b): a degree-3
  gate on a monochromatic 3-uniform clique is symmetric. gv3 A Bp Cp F = Σ_{v} A v + Σ_{v<w} Bp v w + Σ_{u<v<w} Cp u v w
  (order of the list F). If A ≡ α, Bp ≡ β on pairs and Cp ≡ γ on triples (mod 6), then
  gv3 ≡ |F|α + C(|F|,2)β + C(|F|,3)γ (gv3_sym); for |F| = 36 this is ≡ 0 (gv36: 6 divides 36, 630 and 7140), so every
  degree-3 MOD_6 gate accepts a 36-element monochromatic set. With a 3-uniform Ramsey sequence this extends
  AccDeg2Ramsey to degree 3.
    Trip, gv3, gv3_sym, z0, gv36
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDeg2Ramsey

namespace LibAccDeg3Sym
open LibMod LibAccMod6Sym LibAccDeg2Sym

def Trip (P : Nat → Nat → Nat → Prop) : List Nat → Prop
  | [] => True
  | v :: l => Pairs (P v) l ∧ Trip P l

def gv3 (A : Nat → Nat) (Bp : Nat → Nat → Nat) (Cp : Nat → Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | v :: l => A v + bsum Bp v l + gv (fun _ => 0) (Cp v) l + gv3 A Bp Cp l

/-- **A degree-3 gate on a monochromatic list is symmetric.** -/
theorem gv3_sym (A : Nat → Nat) (Bp : Nat → Nat → Nat) (Cp : Nat → Nat → Nat → Nat) (α β γ : Nat) :
    ∀ F : List Nat, (∀ v, v ∈ F → md 6 (A v) = md 6 α) → Pairs (fun v w => md 6 (Bp v w) = md 6 β) F →
    Trip (fun u v w => md 6 (Cp u v w) = md 6 γ) F →
    md 6 (gv3 A Bp Cp F) = md 6 (F.length * α + ch F.length 2 * β + ch F.length 3 * γ)
  | [], _, _, _ => by
    show md 6 0 = md 6 (0 * α + ch 0 2 * β + ch 0 3 * γ)
    have e2 : ch 0 2 = 0 := rfl
    have e3 : ch 0 3 = 0 := rfl
    rw [Nat.zero_mul, e2, e3, Nat.zero_mul, Nat.zero_mul]
  | v :: l, hA, hB, hC => by
    show md 6 (A v + bsum Bp v l + gv (fun _ => 0) (Cp v) l + gv3 A Bp Cp l) =
      md 6 ((l.length + 1) * α + ch (l.length + 1) 2 * β + ch (l.length + 1) 3 * γ)
    have hin : md 6 (gv (fun _ => 0) (Cp v) l) = md 6 (l.length * 0 + ch l.length 2 * γ) :=
      gv_sym (fun _ => 0) (Cp v) 0 γ l (fun _ _ => rfl) hC.1
    have e : (l.length + 1) * α + ch (l.length + 1) 2 * β + ch (l.length + 1) 3 * γ =
        (α + l.length * β + (l.length * 0 + ch l.length 2 * γ)) +
          (l.length * α + ch l.length 2 * β + ch l.length 3 * γ) := by
      show (l.length + 1) * α + (ch l.length 1 + ch l.length 2) * β + (ch l.length 2 + ch l.length 3) * γ = _
      rw [ch1]
      generalize l.length = n
      generalize ch n 2 = c
      generalize ch n 3 = d
      lib_nat
    rw [e]
    exact cong_add (cong_add (cong_add (hA v (List.Mem.head _)) (bsum_sym Bp v β l hB.1)) hin)
      (gv3_sym A Bp Cp α β γ l (fun u hu => hA u (List.Mem.tail _ hu)) hB.2 hC.2)

theorem z0 (c x : Nat) (h : md 6 c = 0) : md 6 (c * x) = 0 := by
  rw [md_mul (by decide : 0 < 6), h, Nat.zero_mul]
  rfl

set_option maxRecDepth 200000 in
/-- **36 elements: every degree-3 MOD_6 gate accepts.** -/
theorem gv36 (A : Nat → Nat) (Bp : Nat → Nat → Nat) (Cp : Nat → Nat → Nat → Nat) (α β γ : Nat) (F : List Nat)
    (hl : F.length = 36) (hA : ∀ v, v ∈ F → md 6 (A v) = md 6 α)
    (hB : Pairs (fun v w => md 6 (Bp v w) = md 6 β) F) (hC : Trip (fun u v w => md 6 (Cp u v w) = md 6 γ) F) :
    md 6 (gv3 A Bp Cp F) = 0 := by
  rw [gv3_sym A Bp Cp α β γ F hA hB hC, hl]
  have e2 : ch 36 2 = 630 := by decide
  have e3 : ch 36 3 = 7140 := by decide
  rw [e2, e3, md_add (by decide : 0 < 6), md_add (by decide : 0 < 6) (36 * α), z0 36 α (by decide),
    z0 630 β (by decide), z0 7140 γ (by decide)]
  rfl

end LibAccDeg3Sym

#print axioms LibAccDeg3Sym.gv3_sym
#print axioms LibAccDeg3Sym.z0
#print axioms LibAccDeg3Sym.gv36
