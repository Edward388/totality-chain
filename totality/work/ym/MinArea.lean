/-
  ym/MinArea — T27, cycle 51: **minimal-area certificates** (the hypothesis A_min of wilson_area_law).
  Let fs be link cochains (vectors over the links) with ⟨W, f⟩ odd for every f ∈ fs, such that no plaquette pairs oddly with
  two of them. Then every surface C ⊆ P with ∂C = W (all link multiplicities of W + Σ_{q ∈ C} q even) has #C ≥ |fs|:
  ⟨W + Σ_C q, f⟩ is even, so some q ∈ C pairs oddly with f; distinct f use distinct plaquettes.
    parity_add, parity_mul, dot_comm, dot_zaddL, dot_even
    sdot, dot_selS     ⟨selS n P C, f⟩ = ⟨n, f⟩ + Σ_{q ∈ C} ⟨q, f⟩
    hitC, hit_pos      odd Σ ⇒ some selected plaquette pairs oddly
    oddCnt, sum_hit    Σ_f hitC ≤ #C when every plaquette pairs oddly with ≤ 1 certificate
    min_area           #C ≥ |fs|
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.WilsonArea

namespace MinArea

open YMChain GKS StrongZ2 S2cComp S2cSplit AnimalTouch AnimalDeg

theorem parity_add (a : Nat) : ∀ b, parity (a + b) = (parity a == parity b)
  | 0 => by cases parity a <;> rfl
  | b + 1 => by
    show (!(parity (a + b))) = (parity a == !(parity b))
    rw [parity_add a b]; cases parity a <;> cases parity b <;> rfl

theorem parity_mul (a : Nat) : ∀ b, parity (a * b) = (parity a || parity b)
  | 0 => by cases parity a <;> rfl
  | b + 1 => by
    show parity (a * b + a) = (parity a || !(parity b))
    rw [parity_add, parity_mul a b]; cases parity a <;> cases parity b <;> rfl

theorem dot_comm : ∀ a b : List Nat, dot a b = dot b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
    show x * y + dot a b = y * x + dot b a
    rw [Nat.mul_comm, dot_comm a b]

theorem dot_zaddL (a b f : List Nat) : dot (zadd a b) f = dot a f + dot b f := by
  rw [dot_comm, dot_zadd, dot_comm f a, dot_comm f b]

theorem dot_even : ∀ (x f : List Nat), evenAll x = true → parity (dot x f) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: x, b :: f, h => by
    show parity (a * b + dot x f) = true
    rw [parity_add, parity_mul, and_l _ _ h, dot_even x f (and_r _ _ h)]; rfl

def sdot : List (List Nat) → List Bool → List Nat → Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | q :: P, b :: C, f => (if b = true then dot q f else 0) + sdot P C f

theorem dot_selS : ∀ (n : List Nat) (P : List (List Nat)) (C : List Bool) (f : List Nat),
    dot (selS n P C) f = dot n f + sdot P C f
  | n, [], _, _ => rfl
  | n, _ :: _, [], _ => rfl
  | n, q :: P, b :: C, f => by
    show dot (if b = true then selS (zadd n q) P C else selS n P C) f = dot n f + ((if b = true then dot q f else 0) + sdot P C f)
    by_cases hb : b = true
    · rw [FiniteRecChain.ite_pos' _ _ hb, FiniteRecChain.ite_pos' _ _ hb, dot_selS (zadd n q) P C f, dot_zaddL, Nat.add_assoc]
    · rw [FiniteRecChain.ite_neg' _ _ hb, FiniteRecChain.ite_neg' _ _ hb, dot_selS n P C f, Nat.zero_add]

def hitC : List (List Nat) → List Bool → List Nat → Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | q :: P, b :: C, f => (if (b && !(parity (dot q f))) = true then 1 else 0) + hitC P C f

theorem hit_pos : ∀ (P : List (List Nat)) (C : List Bool) (f : List Nat), parity (sdot P C f) = false → 1 ≤ hitC P C f
  | [], _, _, h => absurd h (fun e => Bool.noConfusion e)
  | _ :: _, [], _, h => absurd h (fun e => Bool.noConfusion e)
  | q :: P, b :: C, f, h => by
    show 1 ≤ (if (b && !(parity (dot q f))) = true then 1 else 0) + hitC P C f
    have h' : parity ((if b = true then dot q f else 0) + sdot P C f) = false := h
    by_cases hq : (b && !(parity (dot q f))) = true
    · rw [FiniteRecChain.ite_pos' _ _ hq]; exact Nat.le_add_right 1 _
    · rw [FiniteRecChain.ite_neg' _ _ hq, Nat.zero_add]
      apply hit_pos P C f
      rw [parity_add] at h'
      by_cases hb : b = true
      · rw [FiniteRecChain.ite_pos' _ _ hb] at h'
        have hp : parity (dot q f) = true := by
          cases hd : parity (dot q f) with
          | true => rfl
          | false => exact absurd (by rw [hb, hd]; rfl) hq
        rw [hp] at h'
        cases hs : parity (sdot P C f) with
        | false => rfl
        | true => rw [hs] at h'; exact absurd h' (fun e => Bool.noConfusion e)
      · rw [FiniteRecChain.ite_neg' _ _ hb] at h'
        cases hs : parity (sdot P C f) with
        | false => rfl
        | true => rw [hs] at h'; exact absurd h' (fun e => Bool.noConfusion e)

def oddCnt (q : List Nat) : List (List Nat) → Nat
  | [] => 0
  | f :: fs => (if parity (dot q f) = false then 1 else 0) + oddCnt q fs

def sumF (g : List Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | f :: fs => g f + sumF g fs

def oneEach : List (List Nat) → List (List Nat) → Prop
  | [], _ => True
  | q :: P, fs => oddCnt q fs ≤ 1 ∧ oneEach P fs

theorem sumF_add (g h : List Nat → Nat) : ∀ fs, sumF (fun f => g f + h f) fs = sumF g fs + sumF h fs
  | [] => rfl
  | f :: fs => by
    show (g f + h f) + sumF (fun f => g f + h f) fs = (g f + sumF g fs) + (h f + sumF h fs)
    rw [sumF_add g h fs]
    generalize g f = a; generalize h f = b; generalize sumF g fs = u; generalize sumF h fs = v
    lib_nat

theorem sumF_zero : ∀ fs, sumF (fun _ => 0) fs = 0
  | [] => rfl
  | _ :: fs => by show 0 + sumF (fun _ => 0) fs = 0; rw [sumF_zero fs]

theorem sumF_odd (q : List Nat) : ∀ fs, sumF (fun f => if (true && !(parity (dot q f))) = true then 1 else 0) fs = oddCnt q fs
  | [] => rfl
  | f :: fs => by
    show (if (true && !(parity (dot q f))) = true then 1 else 0) + sumF _ fs = (if parity (dot q f) = false then 1 else 0) + oddCnt q fs
    rw [sumF_odd q fs]
    cases parity (dot q f) <;> rfl

theorem sum_hit : ∀ (P : List (List Nat)) (C : List Bool) (fs : List (List Nat)), P.length = C.length → oneEach P fs →
    sumF (fun f => hitC P C f) fs ≤ cnt C
  | [], [], fs, _, _ => by rw [show sumF (fun f => hitC [] [] f) fs = sumF (fun _ => 0) fs from rfl, sumF_zero]; exact Nat.le_refl 0
  | q :: P, b :: C, fs, h, ho => by
    show sumF (fun f => (if (b && !(parity (dot q f))) = true then 1 else 0) + hitC P C f) fs ≤ (if b = true then 1 else 0) + cnt C
    rw [sumF_add]
    apply Nat.add_le_add _ (sum_hit P C fs (Nat.succ.inj h) ho.2)
    cases b with
    | false => rw [show sumF (fun f => if (false && !(parity (dot q f))) = true then 1 else 0) fs = sumF (fun _ => 0) fs from rfl, sumF_zero]
               exact Nat.le_refl 0
    | true => rw [sumF_odd]; exact ho.1

theorem sumF_ge : ∀ (g : List Nat → Nat) (fs : List (List Nat)), (∀ f, memL f fs → 1 ≤ g f) → fs.length ≤ sumF g fs
  | _, [], _ => Nat.le_refl 0
  | g, f :: fs, h => by
    show fs.length + 1 ≤ g f + sumF g fs
    rw [Nat.add_comm]
    exact Nat.add_le_add (h f (Or.inl rfl)) (sumF_ge g fs (fun x hx => h x (Or.inr hx)))

/-- **Minimal-area certificate: every surface spanning W has at least |fs| plaquettes.** -/
theorem min_area (nW : List Nat) (P : List (List Nat)) (fs : List (List Nat))
    (hW : ∀ f, memL f fs → parity (dot nW f) = false) (ho : oneEach P fs) :
    ∀ C : List Bool, P.length = C.length → evenAll (selS nW P C) = true → fs.length ≤ cnt C := by
  intro C hl he
  apply Nat.le_trans _ (sum_hit P C fs hl ho)
  apply sumF_ge
  intro f hf
  apply hit_pos
  have h := dot_even _ f he
  rw [dot_selS, parity_add, hW f hf] at h
  cases hs : parity (sdot P C f) with
  | false => rfl
  | true => rw [hs] at h; exact absurd h (fun e => Bool.noConfusion e)

end MinArea

#print axioms MinArea.parity_add
#print axioms MinArea.parity_mul
#print axioms MinArea.dot_comm
#print axioms MinArea.dot_zaddL
#print axioms MinArea.dot_even
#print axioms MinArea.sdot
#print axioms MinArea.dot_selS
#print axioms MinArea.hitC
#print axioms MinArea.hit_pos
#print axioms MinArea.oddCnt
#print axioms MinArea.sumF
#print axioms MinArea.oneEach
#print axioms MinArea.sumF_add
#print axioms MinArea.sumF_zero
#print axioms MinArea.sumF_odd
#print axioms MinArea.sum_hit
#print axioms MinArea.sumF_ge
#print axioms MinArea.min_area
