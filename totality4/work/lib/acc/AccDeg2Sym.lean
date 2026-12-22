/-
  lib/acc/AccDeg2Sym.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 156: a degree-2 gate on a
  monochromatic clique is symmetric. The value of a degree-2 gate on a chosen list F of variables is
  gv A Bp F = Σ_{v ∈ F} A v + Σ_{v before w in F} Bp v w. If all A v ≡ α and all Bp v w ≡ β (mod 6) on F, then
  gv ≡ |F|·α + C(|F|,2)·β (gv_sym), and for |F| = 12 this is ≡ 0 (gv12: 6 | 12 and 6 | 66) — every MOD_6 gate of
  degree 2 accepts a 12-element monochromatic clique. With AccRamsey this removes the cross-window terms (W34).
    Pairs, bsum, gv, cong_add, cong_mul, ch1, bsum_sym, gv_sym, gv12
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRamsey

namespace LibAccDeg2Sym
open LibMod LibAccMod6Sym

def Pairs (P : Nat → Nat → Prop) : List Nat → Prop
  | [] => True
  | v :: l => (∀ w, w ∈ l → P v w) ∧ Pairs P l

def bsum (Bp : Nat → Nat → Nat) (v : Nat) : List Nat → Nat
  | [] => 0
  | w :: l => Bp v w + bsum Bp v l

def gv (A : Nat → Nat) (Bp : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | v :: l => A v + bsum Bp v l + gv A Bp l

theorem cong_add {x x' y y' : Nat} (hx : md 6 x = md 6 x') (hy : md 6 y = md 6 y') :
    md 6 (x + y) = md 6 (x' + y') := by
  rw [md_add (by decide : 0 < 6) x y, md_add (by decide : 0 < 6) x' y', hx, hy]

theorem cong_mul (c : Nat) {y y' : Nat} (hy : md 6 y = md 6 y') : md 6 (c * y) = md 6 (c * y') := by
  rw [md_mul (by decide : 0 < 6) c y, md_mul (by decide : 0 < 6) c y', hy]

theorem ch1 : ∀ n, ch n 1 = n
  | 0 => rfl
  | n + 1 => by
    show ch n 0 + ch n 1 = n + 1
    rw [ch1 n]
    have e : ch n 0 = 1 := by cases n <;> rfl
    rw [e]
    exact Nat.add_comm 1 n

theorem bsum_sym (Bp : Nat → Nat → Nat) (v β : Nat) : ∀ l : List Nat, (∀ w, w ∈ l → md 6 (Bp v w) = md 6 β) →
    md 6 (bsum Bp v l) = md 6 (l.length * β)
  | [], _ => by
    show md 6 0 = md 6 (0 * β)
    rw [Nat.zero_mul]
  | w :: l, h => by
    show md 6 (Bp v w + bsum Bp v l) = md 6 ((l.length + 1) * β)
    rw [Nat.succ_mul, Nat.add_comm (l.length * β) β]
    exact cong_add (h w (List.Mem.head _)) (bsum_sym Bp v β l (fun u hu => h u (List.Mem.tail _ hu)))

/-- **A degree-2 gate on a monochromatic list is symmetric.** -/
theorem gv_sym (A : Nat → Nat) (Bp : Nat → Nat → Nat) (α β : Nat) : ∀ F : List Nat,
    (∀ v, v ∈ F → md 6 (A v) = md 6 α) → Pairs (fun v w => md 6 (Bp v w) = md 6 β) F →
    md 6 (gv A Bp F) = md 6 (F.length * α + ch F.length 2 * β)
  | [], _, _ => by
    show md 6 0 = md 6 (0 * α + ch 0 2 * β)
    have e : ch 0 2 = 0 := rfl
    rw [Nat.zero_mul, e, Nat.zero_mul]
  | v :: l, hA, hB => by
    show md 6 (A v + bsum Bp v l + gv A Bp l) = md 6 ((l.length + 1) * α + ch (l.length + 1) 2 * β)
    have e : (l.length + 1) * α + ch (l.length + 1) 2 * β =
        (α + l.length * β) + (l.length * α + ch l.length 2 * β) := by
      show (l.length + 1) * α + (ch l.length 1 + ch l.length 2) * β = _
      rw [ch1]
      generalize l.length = n
      generalize ch n 2 = c
      lib_nat
    rw [e]
    exact cong_add (cong_add (hA v (List.Mem.head _)) (bsum_sym Bp v β l hB.1))
      (gv_sym A Bp α β l (fun u hu => hA u (List.Mem.tail _ hu)) hB.2)

/-- **12 elements: every degree-2 MOD_6 gate accepts.** -/
theorem gv12 (A : Nat → Nat) (Bp : Nat → Nat → Nat) (α β : Nat) (F : List Nat) (hl : F.length = 12)
    (hA : ∀ v, v ∈ F → md 6 (A v) = md 6 α) (hB : Pairs (fun v w => md 6 (Bp v w) = md 6 β) F) :
    md 6 (gv A Bp F) = 0 := by
  rw [gv_sym A Bp α β F hA hB, hl]
  have e : ch 12 2 = 66 := by decide
  rw [e]
  apply md_zero_of_dvd (by decide : 0 < 6)
  exact ⟨2 * α + 11 * β, by lib_nat⟩

end LibAccDeg2Sym

#print axioms LibAccDeg2Sym.cong_add
#print axioms LibAccDeg2Sym.cong_mul
#print axioms LibAccDeg2Sym.ch1
#print axioms LibAccDeg2Sym.bsum_sym
#print axioms LibAccDeg2Sym.gv_sym
#print axioms LibAccDeg2Sym.gv12
