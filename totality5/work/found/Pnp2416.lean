/-
  T330 piece 2416. found/Pnp2416 -- the loop of the end-case scan (cell 3, step (S0')).

  orN g j f is g j || ... || g (j + f - 1); orN_iff states it as an existence. scanB k z0 j f is orN of the test
  "U accepts enc z0 (rev (itr i []))". loop_run: from 125 in scP k with Inv z0 B (itr j []) and j + f = E, where
  E + 1 = 2^(B+1), the scan reaches 293 if scanB k z0 j f is true and 295 if it is false, within (f+1) Kb steps,
  for any Kb that bounds itB on words of length at most B and ltB B (B+1). The registers below 90 other than 62
  are kept (Fr). len_E: the word itr E [] has length at most B+1. scan_iff: scanB k z0 0 E is true exactly when
  U accepts enc z0 W for some W of length at most B (Pnp2411.enum_iff).
    * orN, orN_iff, scanB, fr_trans, len_E, ltB_mono, loop_run, scan_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2415
import lib.Semi

namespace Found.Pnp2416

set_option autoImplicit false

open Found.Pnp20 (revApp)
open Found.Pnp21 (Runs)
open Found.Pnp2400 (uR)
open Found.Pnp2411 (val itr itr_succ val_itr pw_lo pow2_mono lt_iff enum_iff exit_len)
open Found.Pnp2414 (scP)
open Found.Pnp2415 (Inv Fr it_run ltB popA itB ch ch2)

def orN (g : Nat -> Bool) : Nat -> Nat -> Bool
  | _, 0 => false
  | j, f + 1 => g j || orN g (j + 1) f

theorem orN_iff (g : Nat -> Bool) : forall (f j : Nat), orN g j f = true <->
    Exists fun i => j <= i /\ i < j + f /\ g i = true
  | 0, j => by
    constructor
    · intro h
      cases h
    · intro h
      obtain ⟨i, h1, h2, _⟩ := h
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl j)
  | f + 1, j => by
    constructor
    · intro h
      cases e : g j with
      | true => exact ⟨j, Nat.le_refl j, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.add_le_add_left
          (Nat.succ_le_succ (Nat.zero_le f)) j), e⟩
      | false =>
        have h' : orN g (j + 1) f = true := by
          have t : (g j || orN g (j + 1) f) = true := h
          rw [e] at t
          exact t
        obtain ⟨i, h1, h2, h3⟩ := (orN_iff g f (j + 1)).1 h'
        have e2 : j + 1 + f = j + (f + 1) := by lib_nat
        rw [e2] at h2
        exact ⟨i, Nat.le_of_succ_le h1, h2, h3⟩
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := h
      show (g j || orN g (j + 1) f) = true
      cases Nat.lt_or_ge j i with
      | inl hl =>
        have e2 : j + (f + 1) = j + 1 + f := by lib_nat
        rw [e2] at h2
        rw [(orN_iff g f (j + 1)).2 ⟨i, hl, h2, h3⟩]
        cases g j <;> rfl
      | inr hg =>
        have e : i = j := Nat.le_antisymm hg h1
        rw [e] at h3
        rw [h3]
        rfl

def scanB (k : Nat) (z0 : List Bool) (j f : Nat) : Bool :=
  orN (fun i => uR k z0 (revApp (itr i []) [])) j f

theorem fr_trans (y q r : Nat -> List Bool) (h1 : Fr y q) (h2 : Fr q r) : Fr y r :=
  fun j hj h62 => (h2 j hj h62).trans (h1 j hj h62)

theorem len_E (B E : Nat) (hE : E + 1 = 2 ^ (B + 1)) : (itr E []).length <= B + 1 := by
  cases Nat.lt_or_ge (B + 1) (itr E []).length with
  | inr hg => exact hg
  | inl hl =>
    have a := Nat.le_trans (pow2_mono (B + 1 + 1) _ hl) (pw_lo (itr E []))
    rw [val_itr] at a
    have a' : 2 ^ (B + 1 + 1) <= 2 ^ (B + 1) := by
      rw [← hE]
      have e : val [] + E + 1 = E + 1 := by
        show 0 + E + 1 = E + 1
        rw [Nat.zero_add]
      rw [← e]
      exact a
    have b : 2 ^ (B + 1) < 2 ^ (B + 1 + 1) := by
      show 2 ^ (B + 1) < 2 ^ (B + 1) * 2
      have p : 1 <= 2 ^ (B + 1) := Nat.le_trans (Nat.le_succ 1) (Found.Pnp2403.pow_ge 1 B)
      have e : 2 ^ (B + 1) * 2 = 2 ^ (B + 1) + 2 ^ (B + 1) := by lib_nat
      rw [e]
      exact Nat.add_lt_add_left p _
    exact absurd (Nat.lt_of_lt_of_le b a') (Nat.lt_irrefl _)

theorem ltB_mono (B L : Nat) (h : L <= B + 1) : ltB B L <= ltB B (B + 1) :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 10 h) 3) _) _

theorem loop_run (k : Nat) (z0 : List Bool) (B E Kb : Nat) (hE : E + 1 = 2 ^ (B + 1)) (x0 : Nat -> List Bool)
    (hK : forall WR : List Bool, Nat.ble WR.length B = true -> itB k z0 B WR <= Kb) (hL : ltB B (B + 1) <= Kb) :
    forall (f j N : Nat) (y : Nat -> List Bool), j + f = E -> Runs (scP k) N 0 x0 125 y -> Inv z0 B (itr j []) y ->
    Exists fun M => Exists fun q => M <= N + (f + 1) * Kb /\
      Runs (scP k) M 0 x0 (Found.Pnp70.bsel (scanB k z0 j f) 293 295) q /\ Fr y q
  | 0, j, N, y, hj, h, hI => by
    have hj' : j = E := hj
    rw [hj'] at hI
    have hb := exit_len B E hE
    obtain ⟨M, q, bM, rq, fq⟩ := (it_run k z0 B (itr E []) N x0 y h hI).1 hb
    refine Exists.intro M (Exists.intro q (And.intro ?_ (And.intro rq fq)))
    have e : N + (0 + 1) * Kb = N + Kb := by lib_nat
    rw [e]
    exact Nat.le_trans bM (Nat.add_le_add_left (Nat.le_trans (ltB_mono B _ (len_E B E hE)) hL) N)
  | f + 1, j, N, y, hj, h, hI => by
    have hjE : j < E := by
      rw [← hj]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le f)) j)
    have hv : val (itr j []) < E := by
      rw [val_itr]
      show 0 + j < E
      rw [Nat.zero_add]
      exact hjE
    have hb : Nat.ble (itr j []).length B = true :=
      Found.Pnp2404.le_ble _ _ ((lt_iff B E hE (itr j [])).1 hv)
    have it := (it_run k z0 B (itr j []) N x0 y h hI).2 hb
    have hK' := hK (itr j []) hb
    cases hu : uR k z0 (revApp (itr j []) []) with
    | true =>
      obtain ⟨M, q, bM, rq, fq⟩ := it.1 hu
      have es : scanB k z0 j (f + 1) = true := by
        show (uR k z0 (revApp (itr j []) []) || scanB k z0 (j + 1) f) = true
        rw [hu]
        rfl
      rw [es]
      refine Exists.intro M (Exists.intro q (And.intro ?_ (And.intro rq fq)))
      have a : popA k z0 B (itr j []) <= Kb := Nat.le_trans (Nat.le_add_right _ _) hK'
      have e : N + (f + 1 + 1) * Kb = N + Kb + (f + 1) * Kb := by lib_nat
      rw [e]
      exact Nat.le_trans bM (Nat.le_trans (Nat.add_le_add_left a N) (Nat.le_add_right _ _))
    | false =>
      obtain ⟨M, q, bM, rq, iq, fq⟩ := it.2 hu
      rw [← itr_succ] at iq
      have hj2 : j + 1 + f = E := by
        rw [← hj]
        lib_nat
      obtain ⟨M', q', bM', rq', fq'⟩ := loop_run k z0 B E Kb hE x0 hK hL f (j + 1) M q hj2 rq iq
      have es : scanB k z0 j (f + 1) = scanB k z0 (j + 1) f := by
        show (uR k z0 (revApp (itr j []) []) || scanB k z0 (j + 1) f) = scanB k z0 (j + 1) f
        rw [hu]
        rfl
      rw [es]
      refine Exists.intro M' (Exists.intro q' (And.intro ?_ (And.intro rq' (fr_trans y q q' fq fq'))))
      have a := Nat.le_trans bM (Nat.add_le_add_left hK' N)
      have b := ch2 M M' N Kb ((f + 1) * Kb) a bM'
      have e : N + (Kb + (f + 1) * Kb) = N + (f + 1 + 1) * Kb := by lib_nat
      rw [e] at b
      exact b

theorem scan_iff (k : Nat) (z0 : List Bool) (B E : Nat) (hE : E + 1 = 2 ^ (B + 1)) :
    scanB k z0 0 E = true <-> Exists fun w : List Bool => w.length <= B /\ uR k z0 w = true := by
  refine Iff.trans (orN_iff _ E 0) (Iff.trans ?_ (enum_iff B E hE (uR k z0)).symm)
  constructor
  · intro h
    obtain ⟨i, _, h2, h3⟩ := h
    rw [Nat.zero_add] at h2
    exact ⟨i, h2, h3⟩
  · intro h
    obtain ⟨i, h2, h3⟩ := h
    refine ⟨i, Nat.zero_le i, ?_, h3⟩
    rw [Nat.zero_add]
    exact h2

end Found.Pnp2416

#print axioms Found.Pnp2416.orN_iff
#print axioms Found.Pnp2416.fr_trans
#print axioms Found.Pnp2416.len_E
#print axioms Found.Pnp2416.ltB_mono
#print axioms Found.Pnp2416.loop_run
#print axioms Found.Pnp2416.scan_iff
