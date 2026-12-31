/-
  lib/EulerPhi.lean — T46 shared library, cycle 215: Euler's theorem a^φ(n) ≡ 1 (mod n),  gcd(a, n) = 1.

    dn n                [n−1, …, 0]
    units n             list of x < n with gcd(x, n) = 1,  length φ(n) (len_units)
    cop_mul_left        gcd(a, n) = gcd(y, n) = 1 ⇒ gcd(a y, n) = 1
    euler_zn            in ℤ/n, (mk a)^φ(n) = 1        (n = k+1 ≥ 2)
    euler_phi           md n (a^φ(n)) = 1
  Proof: x ↦ a x mod n permutes the list of units (ProdPerm), Π (a x) = a^φ(n) Π x, and Π x is invertible.
  Lean 4 core only, no axioms.
-/
import lib.ProdPerm
import lib.PhiMul
import lib.LegCompute

namespace LibEulerPhi
open LibSemi LibPoly LibDist LibProdPerm LibMod LibFastGcd LibGcd LibGcdMul LibBoolNat LibPhi LibTern2 LibPhiMul

def dn : Nat → List Nat
  | 0 => []
  | n + 1 => n :: dn n

theorem lt_of_mem_dn : ∀ {n x : Nat}, x ∈ dn n → x < n
  | n + 1, x, h => by
    cases h with
    | head => exact Nat.lt_succ_self n
    | tail _ h' => exact Nat.lt_trans (lt_of_mem_dn h') (Nat.lt_succ_self n)

theorem mem_dn : ∀ {n x : Nat}, x < n → x ∈ dn n
  | n + 1, x, h => by
    cases LibPrimePow.dvd_dec 1 0 (Nat.lt_succ_self 0) with
    | _ =>
      cases Nat.lt_or_ge x n with
      | inl hl => exact List.Mem.tail n (mem_dn hl)
      | inr hg =>
        have : x = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
        rw [this]; exact List.Mem.head _

theorem dist_dn : ∀ n, Dist (dn n)
  | 0 => trivial
  | n + 1 => ⟨fun b hb e => by rw [e] at hb; exact Nat.lt_irrefl n (lt_of_mem_dn hb), dist_dn n⟩

def pU (n x : Nat) : Bool := Nat.beq (fgcd x n) 1

def units (n : Nat) : List Nat := filt (pU n) (dn n)

theorem len_filt_dn (p : Nat → Bool) : ∀ n, (filt p (dn n)).length = sR n (fun i => cond (p i) 1 0)
  | 0 => rfl
  | n + 1 => by
    show (cond (p n) (n :: filt p (dn n)) (filt p (dn n))).length = sR n _ + cond (p n) 1 0
    cases p n
    · show (filt p (dn n)).length = sR n _ + 0; rw [len_filt_dn p n]; rfl
    · show (filt p (dn n)).length + 1 = sR n _ + 1; rw [len_filt_dn p n]

theorem len_units {n : Nat} (hn : 0 < n) : (units n).length = phi n := by
  rw [phi_sR hn]; exact len_filt_dn _ n

theorem cop_mul_left {a y n : Nat} (ha : fgcd a n = 1) (hy : fgcd y n = 1) : fgcd (a * y) n = 1 := by
  have h1 := fgcd_dvd_left (a * y) n
  have h2 := fgcd_dvd_right (a * y) n
  generalize fgcd (a * y) n = d at h1 h2 ⊢
  have hc : ∀ c, c ∣ d → c ∣ a → c = 1 := fun c hcd hca => by
    have := dvd_fgcd hca (dvd_trans' hcd h2); rw [ha] at this; exact dvd_one' this
  have hdy : d ∣ y := gauss hc (by rw [show y * a = a * y by lib_nat]; exact h1)
  have := dvd_fgcd hdy h2; rw [hy] at this; exact dvd_one' this

theorem mem_map_of (g : Nat → Nat) {x : Nat} : ∀ {l : List Nat}, x ∈ l → g x ∈ l.map g
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | a :: _, List.Mem.tail _ h => List.Mem.tail (g a) (mem_map_of g h)

variable (k : Nat)

theorem pw_eq (x : ZN k) : ∀ e, LibSemi.pw (LibSum.toSemi (znR k)) x e = LibRing.pw (znR k) x e
  | 0 => rfl
  | e + 1 => by show (znR k).mul _ x = (znR k).mul _ x; rw [pw_eq x e]

theorem prod_const (c : ZN k) (f : Nat → ZN k) : ∀ l : List Nat,
    prodL (LibSum.toSemi (znR k)) (fun x => (znR k).mul c (f x)) l =
      (znR k).mul (LibRing.pw (znR k) c l.length) (prodL (LibSum.toSemi (znR k)) f l)
  | [] => by show (znR k).one = (znR k).mul (znR k).one (znR k).one; exact ((znR k).one_mul _).symm
  | x :: l => by
    show (znR k).mul ((znR k).mul c (f x)) (prodL (LibSum.toSemi (znR k)) (fun x => (znR k).mul c (f x)) l)
      = (znR k).mul ((znR k).mul (LibRing.pw (znR k) c l.length) c) ((znR k).mul (f x) (prodL (LibSum.toSemi (znR k)) f l))
    rw [prod_const c f l]
    generalize LibRing.pw (znR k) c l.length = A
    generalize prodL (LibSum.toSemi (znR k)) f l = B
    generalize f x = C
    lib_ring

theorem prod_ext (f g : Nat → ZN k) (h : ∀ x, f x = g x) : ∀ l : List Nat,
    prodL (LibSum.toSemi (znR k)) f l = prodL (LibSum.toSemi (znR k)) g l
  | [] => rfl
  | x :: l => by
    show (znR k).mul (f x) (prodL _ f l) = (znR k).mul (g x) (prodL _ g l)
    rw [h x, prod_ext f g h l]

theorem prod_unit (f : Nat → ZN k) : ∀ l : List Nat, (∀ x, x ∈ l → ∃ y, (znR k).mul (f x) y = (znR k).one) →
    ∃ Q, (znR k).mul (prodL (LibSum.toSemi (znR k)) f l) Q = (znR k).one
  | [], _ => ⟨(znR k).one, (znR k).one_mul _⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := h x (List.Mem.head _)
    obtain ⟨Q, hQ⟩ := prod_unit f l (fun z hz => h z (List.Mem.tail x hz))
    refine ⟨(znR k).mul y Q, ?_⟩
    show (znR k).mul ((znR k).mul (f x) (prodL _ f l)) ((znR k).mul y Q) = _
    have e : ∀ A B C D : ZN k, (znR k).mul ((znR k).mul A B) ((znR k).mul C D)
        = (znR k).mul ((znR k).mul A C) ((znR k).mul B D) := fun A B C D => by lib_ring
    rw [e, hy, hQ]
    exact (znR k).one_mul _

/-- Modular inverse: gcd(x, n) = 1 ⇒ ∃ s, md n (x s) = 1. -/
theorem inv_of_cop (hk : 1 ≤ k) {x : Nat} (hx : fgcd x (k + 1) = 1) : ∃ s, md (k + 1) (x * s) = 1 := by
  have hc : ∀ d, d ∣ x → d ∣ k + 1 → d = 1 := fun d h1 h2 => by
    have := dvd_fgcd h1 h2; rw [hx] at this; exact dvd_one' this
  obtain ⟨s, hs⟩ := LibCRT.inv_mod (pos k) hc
  exact ⟨s, hs.trans (md_of_lt (pos k) (Nat.succ_le_succ hk))⟩

theorem cop_of_inv {x s : Nat} (h : md (k + 1) (x * s) = 1) : fgcd x (k + 1) = 1 := by
  have h1 := fgcd_dvd_left x (k + 1)
  have h2 := fgcd_dvd_right x (k + 1)
  generalize fgcd x (k + 1) = d at h1 h2 ⊢
  have hsp := spec (k + 1) (x * s)
  rw [h] at hsp
  have : d ∣ 1 := dvd_cancel_add (x := (k + 1) * dv (k + 1) (x * s)) (hsp ▸ dvd_mul_right' h1 s)
    (dvd_mul_right' h2 _)
  exact dvd_one' this

/-- **Euler: a^φ(n) = 1 in ℤ/n.** -/
theorem euler_zn (hk : 1 ≤ k) {a : Nat} (ha : fgcd a (k + 1) = 1) :
    LibRing.pw (znR k) (mk k a) (phi (k + 1)) = (znR k).one := by
  let S := LibSum.toSemi (znR k)
  let f : Nat → ZN k := fun x => mk k x
  let σ : Nat → Nat := fun x => md (k + 1) (a * x)
  obtain ⟨s, hs⟩ := inv_of_cop k hk ha
  have memU : ∀ {x}, x ∈ units (k + 1) → x < k + 1 ∧ fgcd x (k + 1) = 1 := fun hx => by
    have ⟨h1, h2⟩ := mem_filt hx; exact ⟨lt_of_mem_dn h1, beq_eq h2⟩
  have toU : ∀ {x}, x < k + 1 → fgcd x (k + 1) = 1 → x ∈ units (k + 1) := fun h1 h2 =>
    filt_mem (mem_dn h1) (show Nat.beq _ 1 = true by rw [h2]; exact LibMod.beq_self 1)
  have hσU : ∀ {x}, x ∈ units (k + 1) → σ x ∈ units (k + 1) := fun hx => by
    have ⟨_, h2⟩ := memU hx
    exact toU (md_lt (pos k) _) (by rw [gcd_md (pos k)]; exact cop_mul_left ha h2)
  have hinj : ∀ x y, x ∈ units (k + 1) → y ∈ units (k + 1) → σ x = σ y → x = y := fun x y hx hy e => by
    have ex : md (k + 1) (s * σ x) = x := by
      show md (k + 1) (s * md (k + 1) (a * x)) = x
      rw [md_mul_r (pos k), show s * (a * x) = (a * s) * x by lib_nat, ← md_mul_l (pos k), hs,
        show 1 * x = x by lib_nat, md_of_lt (pos k) (memU hx).1]
    have ey : md (k + 1) (s * σ y) = y := by
      show md (k + 1) (s * md (k + 1) (a * y)) = y
      rw [md_mul_r (pos k), show s * (a * y) = (a * s) * y by lib_nat, ← md_mul_l (pos k), hs,
        show 1 * y = y by lib_nat, md_of_lt (pos k) (memU hy).1]
    rw [← ex, ← ey, e]
  have hdist : Dist ((units (k + 1)).map σ) := dist_map σ _ (dist_filt _ (dist_dn _)) hinj
  have hVU : ∀ x, x ∈ (units (k + 1)).map σ → x ∈ units (k + 1) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_map' hx; exact hσU hy
  have hUV : ∀ x, x ∈ units (k + 1) → x ∈ (units (k + 1)).map σ := fun x hx => by
    have ⟨hx1, hx2⟩ := memU hx
    have hs1 : fgcd s (k + 1) = 1 := cop_of_inv k (show md (k + 1) (s * a) = 1 by rw [show s * a = a * s by lib_nat]; exact hs)
    have hy : md (k + 1) (s * x) ∈ units (k + 1) :=
      toU (md_lt (pos k) _) (by rw [gcd_md (pos k)]; exact cop_mul_left hs1 hx2)
    have e : σ (md (k + 1) (s * x)) = x := by
      show md (k + 1) (a * md (k + 1) (s * x)) = x
      rw [md_mul_r (pos k), show a * (s * x) = (a * s) * x by lib_nat, ← md_mul_l (pos k), hs,
        show 1 * x = x by lib_nat, md_of_lt (pos k) hx1]
    rw [← e]; exact mem_map_of σ hy
  have hP := prod_dist_eq S f _ _ hdist (dist_filt _ (dist_dn _)) hVU hUV
  rw [prod_map] at hP
  have hfσ : ∀ x, f (σ x) = (znR k).mul (mk k a) (f x) := fun x => LibMod.ext k (by
    show md (k + 1) (md (k + 1) (a * x)) = md (k + 1) (md (k + 1) a * md (k + 1) x)
    rw [md_md (pos k), ← md_mul (pos k)])
  have hP2 : prodL S (fun x => (znR k).mul (mk k a) (f x)) (units (k + 1)) = prodL S f (units (k + 1)) :=
    (prod_ext k _ _ hfσ (units (k + 1))).symm.trans hP
  rw [prod_const, len_units (pos k)] at hP2
  obtain ⟨Q, hQ⟩ := prod_unit k f (units (k + 1)) (fun x hx => by
    obtain ⟨t, ht⟩ := inv_of_cop k hk (memU hx).2
    exact ⟨mk k t, LibMod.ext k (by
      show md (k + 1) (md (k + 1) x * md (k + 1) t) = md (k + 1) 1
      rw [← md_mul (pos k), ht, md_of_lt (pos k) (Nat.succ_le_succ hk)])⟩)
  have e1 : (znR k).mul ((znR k).mul (LibRing.pw (znR k) (mk k a) (phi (k + 1))) (prodL S f (units (k + 1)))) Q
      = (znR k).mul (prodL S f (units (k + 1))) Q := by rw [hP2]
  rw [(znR k).mul_assoc, hQ] at e1
  rw [← e1, (znR k).mul_comm, (znR k).one_mul]

/-- **md n (a^φ(n)) = 1.** -/
theorem euler_phi {n a : Nat} (hn : 2 ≤ n) (ha : fgcd a n = 1) : md n (a ^ phi n) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (LibNatSub.sub_add (show 1 ≤ n from Nat.le_trans (by decide) hn)).symm⟩
  have hk : 1 ≤ k := Nat.le_of_succ_le_succ hn
  have e := congrArg Subtype.val (euler_zn k hk ha)
  rw [LibLegC.pw_val] at e
  rw [e]; exact md_of_lt (pos k) (Nat.succ_le_succ hk)

set_option maxRecDepth 10000 in
example : md 10 (3 ^ phi 10) = 1 := by decide

end LibEulerPhi

#print axioms LibEulerPhi.euler_zn
#print axioms LibEulerPhi.euler_phi

#print axioms LibEulerPhi.lt_of_mem_dn
#print axioms LibEulerPhi.mem_dn
#print axioms LibEulerPhi.dist_dn
#print axioms LibEulerPhi.len_filt_dn
#print axioms LibEulerPhi.len_units
#print axioms LibEulerPhi.cop_mul_left
#print axioms LibEulerPhi.mem_map_of
#print axioms LibEulerPhi.pw_eq
#print axioms LibEulerPhi.prod_const
#print axioms LibEulerPhi.prod_ext
#print axioms LibEulerPhi.prod_unit
#print axioms LibEulerPhi.inv_of_cop
#print axioms LibEulerPhi.cop_of_inv
