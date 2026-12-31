/-
  lib/GaussTwo2.lean — T46 shared library, cycle 315 (G4-2): 2^h in 𝔽_p.

  p = 2h + 1 prime (Prime1 (2h)), 𝔽_p = znR (2h):
    prod_mul / prod_const / prod_app    basics of product lists
    two_pow_even   h = 2a     ⇒ 2^h = (−1)^a
    two_pow_odd    h = 2a + 1 ⇒ 2^h = (−1)^(a+1)
  I.e. 2^((p−1)/2) = 1 ⇔ p ≡ ±1 (mod 8) (with Euler's criterion, the second supplementary law).
  Lean 4 core only, no axioms.
-/
import lib.GaussTwo
import lib.CentralBinom2
import lib.NoZDBasics

namespace LibGaussTwo2
open DetChain LibRing LibSum LibSemi LibProdPerm LibGaussTwo LibMod LibZp LibPoly

variable {R : Type} (K : CRing R)

theorem prod_mul (f g : Nat → R) : ∀ l : List Nat,
    prodL (toSemi K) (fun x => K.mul (f x) (g x)) l = K.mul (prodL (toSemi K) f l) (prodL (toSemi K) g l)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | a :: l => by
    show K.mul (K.mul (f a) (g a)) (prodL (toSemi K) (fun x => K.mul (f x) (g x)) l)
      = K.mul (K.mul (f a) (prodL (toSemi K) f l)) (K.mul (g a) (prodL (toSemi K) g l))
    rw [prod_mul f g l]; lib_ring

theorem prod_const (c : R) : ∀ l : List Nat, prodL (toSemi K) (fun _ => c) l = pw K c l.length
  | [] => rfl
  | a :: l => by
    show K.mul c (prodL (toSemi K) (fun _ => c) l) = K.mul (pw K c l.length) c
    rw [prod_const c l]; lib_ring

theorem prod_app (f : Nat → R) : ∀ l m : List Nat, prodL (toSemi K) f (l ++ m) = K.mul (prodL (toSemi K) f l) (prodL (toSemi K) f m)
  | [], m => by show prodL (toSemi K) f m = K.mul K.one (prodL (toSemi K) f m); lib_ring
  | a :: l, m => by
    show K.mul (f a) (prodL (toSemi K) f (l ++ m)) = K.mul (K.mul (f a) (prodL (toSemi K) f l)) _
    rw [prod_app f l m]; lib_ring

theorem prod_ext (f g : Nat → R) : ∀ l : List Nat, (∀ x, x ∈ l → f x = g x) → prodL (toSemi K) f l = prodL (toSemi K) g l
  | [], _ => rfl
  | a :: l, h => by
    show K.mul (f a) _ = K.mul (g a) _
    rw [h a (.head _), prod_ext f g l (fun x hx => h x (.tail _ hx))]

theorem map_map' (g h : Nat → Nat) : ∀ l : List Nat, (l.map h).map g = l.map (fun x => g (h x))
  | [] => rfl
  | a :: l => by show g (h a) :: (l.map h).map g = g (h a) :: l.map (fun x => g (h x)); rw [map_map' g h l]

theorem oneTo_split (a c : Nat) : oneTo (a + c) = oneTo a ++ (rng c).map (fun i => a + i + 1) := by
  unfold oneTo
  rw [rng_add, LibSum.map_app, map_map']

section Fp
variable (h : Nat) (hp : Prime1 (2 * h))

def sG (j : Nat) : ZN (2 * h) := cond (Nat.ble (2 * j) h) (znR (2 * h)).one ((znR (2 * h)).neg (znR (2 * h)).one)

theorem cast_two_j (j : Nat) (hj : j ≤ h) :
    castN (znR (2 * h)) (2 * j) = (znR (2 * h)).mul (sG h j) (castN (znR (2 * h)) (fG h j)) := by
  cases Nat.lt_or_ge h (2 * j) with
  | inr hs => rw [fG_small hs]; unfold sG; rw [Nat.ble_eq_true_of_le hs]; show _ = (znR (2 * h)).mul (znR (2 * h)).one _; lib_ring
  | inl hl =>
    rw [fG_large hl]; unfold sG
    rw [show Nat.ble (2 * j) h = false from by
      cases e : Nat.ble (2 * j) h with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt hl)]
    have hle : 2 * j ≤ 2 * h + 1 := Nat.le_trans (show 2 * j ≤ 2 * h by
      rw [show 2 * j = j + j by lib_nat, show 2 * h = h + h by lib_nat]; exact Nat.add_le_add hj hj) (Nat.le_succ _)
    have e : (znR (2 * h)).add (castN (znR (2 * h)) ((2 * h + 1) - 2 * j)) (castN (znR (2 * h)) (2 * j)) = (znR (2 * h)).zero := by
      rw [← LibBinom.castN_add, LibNatSub.sub_add hle]; exact LibCentralBinom2.two_h_zero h
    show _ = (znR (2 * h)).mul ((znR (2 * h)).neg (znR (2 * h)).one) _
    have t : castN (znR (2 * h)) (2 * j) = (znR (2 * h)).add (castN (znR (2 * h)) (2 * j))
      ((znR (2 * h)).neg ((znR (2 * h)).add (castN (znR (2 * h)) ((2 * h + 1) - 2 * j)) (castN (znR (2 * h)) (2 * j)))) := by
      rw [e]; lib_ring
    rw [t]; lib_ring

theorem cast_ne (j : Nat) (h1 : 1 ≤ j) (hj : j ≤ h) : castN (znR (2 * h)) j ≠ (znR (2 * h)).zero := by
  obtain ⟨i, e⟩ := LibNatSub.le_ex h1
  rw [e, show 1 + i = i + 1 by lib_nat]
  rw [e, show 1 + i = i + 1 by lib_nat] at hj
  exact LibCentralBinom2.nz_lt h i (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hj)
    (by rw [show 2 * h = h + h by lib_nat]; exact Nat.le_add_right h h))

theorem one_ne (hpos : 1 ≤ h) : (znR (2 * h)).one ≠ (znR (2 * h)).zero := fun e =>
  LibCentralBinom2.nz_lt h 0 (Nat.lt_of_lt_of_le hpos (by rw [show 2 * h = h + h by lib_nat]; exact Nat.le_add_right h h))
    (by show (znR (2 * h)).add (znR (2 * h)).one (znR (2 * h)).zero = _; rw [e]; lib_ring)

include hp in
theorem prod_ne (hpos : 1 ≤ h) : ∀ (l : List Nat), (∀ x, x ∈ l → 1 ≤ x ∧ x ≤ h) →
    prodL (toSemi (znR (2 * h))) (castN (znR (2 * h))) l ≠ (znR (2 * h)).zero
  | [], _ => one_ne h hpos
  | a :: l, hl => LibNoZD.mul_ne (znR (2 * h)) (zp_noZD (2 * h) hp)
      (cast_ne h a (hl a (.head _)).1 (hl a (.head _)).2) (prod_ne hpos l (fun x hx => hl x (.tail _ hx)))

theorem len_rng' (c : Nat) : (rng c).length = c := by
  have := len_oneTo c; unfold oneTo at this; rw [LibEulerFF.len_map] at this; exact this

include hp in
/-- **2^h = (−1)^c** (h = a + c, c = a or a + 1). -/
theorem two_pow (hpos : 1 ≤ h) (a c : Nat) (hac : h = a + c) (hc : c = a ∨ c = a + 1) :
    pw (znR (2 * h)) (castN (znR (2 * h)) 2) h = pw (znR (2 * h)) ((znR (2 * h)).neg (znR (2 * h)).one) c := by
  let K := znR (2 * h)
  let P := prodL (toSemi K) (castN K) (oneTo h)
  have hperm := fG_perm h
  have hA : prodL (toSemi K) (fun j => castN K (fG h j)) (oneTo h) = P := by
    rw [← prod_map (toSemi K) (castN K) (fG h)]
    exact prod_dist_eq (toSemi K) (castN K) _ _ hperm.1 (dist_oneTo h) hperm.2.1 hperm.2.2
  have hB : prodL (toSemi K) (fun j => castN K (2 * j)) (oneTo h)
      = K.mul (prodL (toSemi K) (sG h) (oneTo h)) (prodL (toSemi K) (fun j => castN K (fG h j)) (oneTo h)) := by
    rw [prod_ext K _ (fun j => K.mul (sG h j) (castN K (fG h j))) (oneTo h) (fun j hj => cast_two_j h j (mem_oneTo hj).2)]
    exact prod_mul K _ _ _
  have hC : prodL (toSemi K) (fun j => castN K (2 * j)) (oneTo h) = K.mul (pw K (castN K 2) h) P := by
    rw [prod_ext K _ (fun j => K.mul (castN K 2) (castN K j)) (oneTo h) (fun j _ => LibFrob.castN_mul K 2 j), prod_mul,
      prod_const, len_oneTo]
  have hD : prodL (toSemi K) (sG h) (oneTo h) = pw K (K.neg K.one) c := by
    have hsplit : oneTo h = oneTo a ++ (rng c).map (fun i => a + i + 1) := by rw [hac]; exact oneTo_split a c
    rw [hsplit, prod_app]
    rw [prod_ext K (sG h) (fun _ => K.one) (oneTo a) (fun j hj => by
      have h2 : 2 * j ≤ h := by
        rw [hac]; have := (mem_oneTo hj).2
        exact Nat.le_trans (show 2 * j ≤ a + a by rw [show 2 * j = j + j by lib_nat]; exact Nat.add_le_add this this)
          (Nat.add_le_add_left (by cases hc with
            | inl e => rw [e]; exact Nat.le_refl a
            | inr e => rw [e]; exact Nat.le_succ a) a)
      unfold sG; rw [Nat.ble_eq_true_of_le h2]; rfl)]
    rw [prod_ext K (sG h) (fun _ => K.neg K.one) _ (fun j hj => by
      obtain ⟨i, _, e⟩ := LibEulerFF.mem_map_inv (fun i => a + i + 1) hj
      rw [← e]
      have hl : h < 2 * (a + i + 1) := by
        rw [hac]
        cases hc with
        | inl e2 => rw [e2]; show a + a + 1 ≤ 2 * (a + i + 1); rw [show 2 * (a + i + 1) = (a + a + 1) + (2 * i + 1) by lib_nat]; exact Nat.le_add_right _ _
        | inr e2 => rw [e2]; show a + (a + 1) + 1 ≤ 2 * (a + i + 1); rw [show 2 * (a + i + 1) = (a + (a + 1) + 1) + 2 * i by lib_nat]; exact Nat.le_add_right _ _
      unfold sG
      rw [show Nat.ble (2 * (a + i + 1)) h = false from by
        cases e3 : Nat.ble (2 * (a + i + 1)) h with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true e3) (Nat.not_le_of_lt hl)]
      rfl)]
    rw [prod_const, prod_const, LibFermat.pw_one, LibEulerFF.len_map, len_rng']; lib_ring
  have hE : K.mul (pw K (castN K 2) h) P = K.mul (pw K (K.neg K.one) c) P := by rw [← hC, hB, hA, hD]
  have hP : P ≠ K.zero := prod_ne h hp hpos (oneTo h) (fun x hx => mem_oneTo hx)
  apply LibNoZD.mul_cancel K (zp_noZD (2 * h) hp) P
  · exact hP
  · rw [K.mul_comm, hE, K.mul_comm]

include hp in
theorem two_pow_even (a : Nat) (ha : h = 2 * a) (hpos : 1 ≤ h) :
    pw (znR (2 * h)) (castN (znR (2 * h)) 2) h = pw (znR (2 * h)) ((znR (2 * h)).neg (znR (2 * h)).one) a :=
  two_pow h hp hpos a a (by rw [ha]; lib_nat) (Or.inl rfl)

include hp in
theorem two_pow_odd (a : Nat) (ha : h = 2 * a + 1) :
    pw (znR (2 * h)) (castN (znR (2 * h)) 2) h = pw (znR (2 * h)) ((znR (2 * h)).neg (znR (2 * h)).one) (a + 1) :=
  two_pow h hp (by rw [ha]; exact Nat.succ_le_succ (Nat.zero_le _)) a (a + 1) (by rw [ha]; lib_nat) (Or.inr rfl)

end Fp

end LibGaussTwo2
#print axioms LibGaussTwo2.two_pow
#print axioms LibGaussTwo2.two_pow_even
#print axioms LibGaussTwo2.two_pow_odd

#print axioms LibGaussTwo2.prod_mul
#print axioms LibGaussTwo2.prod_const
#print axioms LibGaussTwo2.prod_app
#print axioms LibGaussTwo2.prod_ext
#print axioms LibGaussTwo2.map_map'
#print axioms LibGaussTwo2.oneTo_split
#print axioms LibGaussTwo2.cast_two_j
#print axioms LibGaussTwo2.cast_ne
#print axioms LibGaussTwo2.one_ne
#print axioms LibGaussTwo2.prod_ne
#print axioms LibGaussTwo2.len_rng'
