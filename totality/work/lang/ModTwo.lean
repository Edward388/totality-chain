/-
  lang/ModTwo — parity of a symbolic index without propext, for the Laplace signs of GalRep.detP (LGL P2d-0, K7c,
  MG9d-3c-3h: the bridge from GalRep.detP to the column determinant needed for Cayley–Hamilton). The core lemmas on
  n % 2 (Nat.add_mod_right, Nat.mod_eq, …) depend on propext (work/AXIOMS_PROBE.txt); here everything is read off
  the definitional unfoldings Nat.mod.eq_def, Nat.modCore.eq_def and the structural recursion Nat.modCore.go:
      the fuel of Nat.modCore.go is irrelevant                                                     (go_fuel)
      (i + 2) % 2 = Nat.modCore.go 2 _ (i + 3) (i + 2) _                                            (mod2_go)
      (j + 1 + 1) % 2 = j % 2                                                                       (mod2_add2)
  so the Laplace sign s_j = (if j % 2 == 0 then 1 else −1) satisfies s_(j+2) = s_j and s_(j+1) = −s_j
  (sg_add2, sg_succ), and a first-row expansion started at the column j + 1 is minus the one started at j
  (lap_shift: lapSum m l (j+1) = −lapSum (m ∘ succ) l j coefficientwise).
    two_pos, go_fuel, go_step, mod2_go, mod2_add2, sg_add2, sg_succ, lap_shift
  Lean 4 core plus lang/GalRep, lang/ZPDeg; proofs by hand (lib_int), no axioms.
-/
import lang.GalRep
import lang.ZPDeg
import lib.IntRing

namespace ModTwo

open NumField GalRep ZPDeg

theorem two_pos : 0 < 2 := Nat.zero_lt_succ 1

/-- **the fuel of Nat.modCore.go is irrelevant.** -/
theorem go_fuel (y : Nat) (hy : 0 < y) : ∀ (F F' x : Nat) (h : x < F) (h' : x < F'),
    Nat.modCore.go y hy F x h = Nat.modCore.go y hy F' x h'
  | 0, _, x, h, _ => absurd h (Nat.not_lt_zero x)
  | _ + 1, 0, x, _, h' => absurd h' (Nat.not_lt_zero x)
  | F + 1, F' + 1, x, h, h' => by
    rw [Nat.modCore.go.eq_def, Nat.modCore.go.eq_def]
    show dite (y ≤ x) (fun _ => Nat.modCore.go y hy F (x - y) _) (fun _ => x)
      = dite (y ≤ x) (fun _ => Nat.modCore.go y hy F' (x - y) _) (fun _ => x)
    exact match Nat.decLe y x with
    | isTrue _ => go_fuel y hy F F' (x - y) _ _
    | isFalse _ => rfl

theorem go_step (y : Nat) (hy : 0 < y) (F x : Nat) (h : x < F + 1) (hyx : y ≤ x) (h2 : x - y < F) :
    Nat.modCore.go y hy (F + 1) x h = Nat.modCore.go y hy F (x - y) h2 := by
  rw [Nat.modCore.go.eq_def]
  show dite (y ≤ x) (fun _ => Nat.modCore.go y hy F (x - y) _) (fun _ => x) = _
  exact match Nat.decLe y x with
  | isTrue _ => rfl
  | isFalse hn => absurd hyx hn

theorem mod2_go (i : Nat) : (i + 2) % 2 = Nat.modCore.go 2 two_pos (i + 2 + 1) (i + 2) (Nat.lt_succ_self _) := by
  show Nat.mod (i + 2) 2 = _
  rw [Nat.mod.eq_def]
  show ite (2 ≤ i + 2) (Nat.modCore (i + 2) 2) (i + 2) = _
  exact match Nat.decLe 2 (i + 2) with
  | isTrue _ => by
    rw [Nat.modCore.eq_def]
    exact match Nat.decLt 0 2 with
    | isTrue _ => rfl
    | isFalse hn => absurd two_pos hn
  | isFalse hn => absurd (Nat.le_add_left 2 i) hn

/-- **(j + 2) % 2 = j % 2.** -/
theorem mod2_add2 : ∀ j : Nat, (j + 1 + 1) % 2 = j % 2
  | 0 => rfl
  | 1 => rfl
  | i + 2 => by
    show (i + 2 + 2) % 2 = (i + 2) % 2
    rw [mod2_go (i + 2), mod2_go i]
    exact (go_step 2 two_pos (i + 2 + 2) (i + 2 + 2) _ (Nat.le_add_left 2 (i + 2))
      (Nat.lt_succ_of_lt (Nat.lt_succ_self (i + 2)))).trans (go_fuel 2 two_pos _ _ _ _ _)

theorem sg_add2 (j : Nat) : (if (j + 1 + 1) % 2 == 0 then (1 : Int) else -1) = (if j % 2 == 0 then 1 else -1) := by
  rw [mod2_add2 j]

/-- **the Laplace sign alternates: s_(j+1) = −s_j.** -/
theorem sg_succ : ∀ j : Nat, (if (j + 1) % 2 == 0 then (1 : Int) else -1) = -(if j % 2 == 0 then 1 else -1)
  | 0 => rfl
  | j + 1 => by
    rw [sg_add2 j, sg_succ j]
    generalize (if j % 2 == 0 then (1 : Int) else -1) = s
    lib_int

/-- **a first-row expansion started at the column j + 1 is minus the one started at j.** -/
theorem lap_shift (minor : Nat → ZP) : ∀ (l : List ZP) (j : Nat),
    PEqMod 0 (lapSum minor l (j + 1)) (scZ (-1) (lapSum (fun i => minor (i + 1)) l j))
  | [], _ => fun i => ⟨0, by
      show cf [] i - cf (scZ (-1) []) i = 0 * 0
      rw [cf_scZ, cf_nil]
      lib_int⟩
  | c :: r, j => fun i => by
    obtain ⟨k, hk⟩ := lap_shift minor r (j + 1) i
    refine ⟨0, ?_⟩
    show cf (addZ (scZ (if (j + 1) % 2 == 0 then 1 else -1) (mulZ c (minor (j + 1)))) (lapSum minor r (j + 1 + 1))) i
      - cf (scZ (-1) (addZ (scZ (if j % 2 == 0 then 1 else -1) (mulZ c (minor (j + 1))))
          (lapSum (fun i => minor (i + 1)) r (j + 1)))) i = 0 * 0
    rw [cf_addZ, cf_scZ, cf_scZ, cf_addZ, cf_scZ, sg_succ j]
    rw [cf_scZ] at hk
    generalize cf (mulZ c (minor (j + 1))) i = X
    generalize cf (lapSum minor r (j + 1 + 1)) i = A at hk ⊢
    generalize cf (lapSum (fun i => minor (i + 1)) r (j + 1)) i = B at hk ⊢
    generalize (if j % 2 == 0 then (1 : Int) else -1) = s
    have e : (-s) * X + A - (-1) * (s * X + B) = A - (-1) * B := by lib_int
    rw [e, hk]
    lib_int

end ModTwo

#print axioms ModTwo.two_pos
#print axioms ModTwo.go_fuel
#print axioms ModTwo.go_step
#print axioms ModTwo.mod2_go
#print axioms ModTwo.mod2_add2
#print axioms ModTwo.sg_add2
#print axioms ModTwo.sg_succ
#print axioms ModTwo.lap_shift
