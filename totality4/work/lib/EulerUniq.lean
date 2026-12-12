/-
  lib/EulerUniq.lean — T46 shared library: the numbers of a finite Euler product are distinct (unique factorization).
    ppow ps es              Π p_i^(e_i)
    vecs E k                all exponent vectors of length k with entries < E
    nums_eq                 EulerFin.nums E ps = (vecs E |ps|).map (ppow ps)
    Dist ps                 the list has no repeated entries
    not_dvd_pow             p, q prime, p ≠ q ⇒ p ∤ q^g
    not_dvd_ppow            p prime, p ∉ ps (all prime) ⇒ p ∤ Π p_i^(e_i)
    ppow_inj                distinct primes: Π p_i^(e_i) = Π p_i^(f_i) (|e| = |f| = |ps|) ⇒ e = f
    euler_vecs              Π_{p ∈ ps} Σ_{e<E} χ(p)^e = Σ over exponent vectors v of χ(Π p_i^(v_i)),
                            and different vectors give different numbers (ppow_inj): a sum over distinct n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerFin
import lib.ValMul

namespace LibEulerUniq
open DetChain LibRing LibSemi LibSum LibEulerFin

/-- Π p_i^(e_i). -/
def ppow : List Nat → List Nat → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | p :: ps, e :: es => p ^ e * ppow ps es

/-- All exponent vectors of length k with entries < E. -/
def vecs (E : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (rng E).flatMap (fun e => (vecs E k).map (fun v => e :: v))

section Lists
variable {A B C : Type}

theorem map_map' (g : A → B) (h : B → C) : ∀ l : List A, (l.map g).map h = l.map (fun a => h (g a))
  | [] => rfl
  | a :: l => by show h (g a) :: (l.map g).map h = h (g a) :: l.map (fun a => h (g a)); rw [map_map' g h l]

theorem map_app' (h : B → C) : ∀ l m : List B, (l ++ m).map h = l.map h ++ m.map h
  | [], _ => rfl
  | a :: l, m => by show h a :: (l ++ m).map h = h a :: (l.map h ++ m.map h); rw [map_app' h l m]

theorem map_flatMap (g : A → List B) (h : B → C) : ∀ l : List A,
    (l.flatMap g).map h = l.flatMap (fun a => (g a).map h)
  | [] => rfl
  | a :: l => by
    show (g a ++ l.flatMap g).map h = (g a).map h ++ l.flatMap (fun a => (g a).map h)
    rw [map_app', map_flatMap g h l]

theorem flatMap_congr (g g' : A → List B) (hg : ∀ a, g a = g' a) : ∀ l : List A, l.flatMap g = l.flatMap g'
  | [] => rfl
  | a :: l => by
    show g a ++ l.flatMap g = g' a ++ l.flatMap g'
    rw [hg a, flatMap_congr g g' hg l]

end Lists

/-- The numbers of the finite Euler product are the products over exponent vectors. -/
theorem nums_eq (E : Nat) : ∀ ps : List Nat, nums E ps = (vecs E ps.length).map (ppow ps)
  | [] => rfl
  | p :: ps => by
    show (rng E).flatMap (fun e => (nums E ps).map (fun m => p ^ e * m))
      = ((rng E).flatMap (fun e => (vecs E ps.length).map (fun v => e :: v))).map (ppow (p :: ps))
    rw [map_flatMap, nums_eq E ps]
    apply flatMap_congr; intro e
    rw [map_map', map_map']
    rfl

/-- No repeated entries. -/
def Dist : List Nat → Prop
  | [] => True
  | p :: ps => (∀ q, q ∈ ps → q ≠ p) ∧ Dist ps

theorem not_dvd_pow {p q : Nat} (hp : LibPrimePow.Prime p) (hq : LibPrimePow.Prime q) (hpq : q ≠ p) :
    ∀ g, ¬ p ∣ q ^ g
  | 0 => fun h => Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le hp.1 (LibPrimePow.le_of_dvd (Nat.lt_succ_self 0) h))
  | g + 1 => fun h => by
    have h' : p ∣ q ^ g * q := h
    cases LibVal.euclid hp h' with
    | inl a => exact not_dvd_pow hp hq hpq g a
    | inr b =>
      cases hq.2 p b with
      | inl e1 => exact Nat.lt_irrefl 1 (e1 ▸ hp.1)
      | inr e2 => exact hpq e2.symm

theorem not_dvd_ppow {p : Nat} (hp : LibPrimePow.Prime p) : ∀ (ps es : List Nat), (∀ q, q ∈ ps → LibPrimePow.Prime q) →
    (∀ q, q ∈ ps → q ≠ p) → ¬ p ∣ ppow ps es
  | [], _, _, _ => fun h => Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le hp.1 (LibPrimePow.le_of_dvd (Nat.lt_succ_self 0) h))
  | _ :: _, [], _, _ => fun h => Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le hp.1 (LibPrimePow.le_of_dvd (Nat.lt_succ_self 0) h))
  | q :: qs, g :: gs, hpr, hne =>
    fun h => (LibVal.euclid hp h).elim (not_dvd_pow hp (hpr q (List.Mem.head _)) (hne q (List.Mem.head _)) g)
      (not_dvd_ppow hp qs gs (fun r hr => hpr r (List.Mem.tail _ hr)) (fun r hr => hne r (List.Mem.tail _ hr)))

/-- **Unique factorization over a list of distinct primes.** -/
theorem ppow_inj : ∀ (ps es fs : List Nat), (∀ q, q ∈ ps → LibPrimePow.Prime q) → Dist ps →
    es.length = ps.length → fs.length = ps.length → ppow ps es = ppow ps fs → es = fs
  | [], [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h, _, _ => nomatch h
  | [], [], _ :: _, _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, _, h, _, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h, _ => nomatch h
  | p :: ps, e :: es, f :: fs, hpr, hd, he, hf, h => by
    have hp := hpr p (List.Mem.head _)
    have hpr' : ∀ q, q ∈ ps → LibPrimePow.Prime q := fun q hq => hpr q (List.Mem.tail _ hq)
    have n1 := not_dvd_ppow hp ps es hpr' hd.1
    have n2 := not_dvd_ppow hp ps fs hpr' hd.1
    have h' : p ^ e * ppow ps es = p ^ f * ppow ps fs := h
    have eef := LibValMul.exp_eq hp.1 n1 n2 h'
    rw [eef] at h'
    have hpos : 0 < p ^ f := LibPrimePow.pow_pos (Nat.lt_trans (Nat.lt_succ_self 0) hp.1) f
    have hm := Nat.eq_of_mul_eq_mul_left hpos h'
    have t := ppow_inj ps es fs hpr' hd.2 (Nat.succ.inj he) (Nat.succ.inj hf) hm
    rw [eef, t]

/-- **Finite Euler product as a sum over exponent vectors** (different vectors give different n by ppow_inj). -/
theorem euler_vecs {R : Type} (K : CRing R) (χ : Nat → R) (h1 : χ 1 = K.one) (hm : ∀ a b, χ (a * b) = K.mul (χ a) (χ b))
    (E : Nat) (ps : List Nat) :
    eprod K χ E ps = sum (toSemi K) (fun v => χ (ppow ps v)) (vecs E ps.length) := by
  rw [euler_fin K χ h1 hm E ps, nums_eq E ps, sum_map]

end LibEulerUniq

#print axioms LibEulerUniq.map_map'
#print axioms LibEulerUniq.map_app'
#print axioms LibEulerUniq.map_flatMap
#print axioms LibEulerUniq.flatMap_congr
#print axioms LibEulerUniq.nums_eq
#print axioms LibEulerUniq.not_dvd_pow
#print axioms LibEulerUniq.not_dvd_ppow
#print axioms LibEulerUniq.ppow_inj
#print axioms LibEulerUniq.euler_vecs
