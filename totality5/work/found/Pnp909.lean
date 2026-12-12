/-
  T330 piece 909. found/Pnp909 -- the record check decides (route (a)-2, route R1: with two halting
  places Acc and Bad, holding no instruction, a run from one start cannot reach both; so the three
  stages of Pnp907 with Boolean pc and acceptance tests reach Acc exactly when all tests hold).

  A run started at a place holding no instruction stays there (halt_stay); runs from the same start
  cannot reach two different halting places (halt_excl). With Pc and Ac given by Booleans pb and ab,
  the machine reaches Acc iff pb, every flag below K, and ab are true (verify_iff).
    * halt_stay, halt_one, halt_excl, verify_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp907
import found.Pnp765

namespace Found.Pnp909

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun istep)
open Found.Pnp799 (IRuns irun_add')
open Found.Pnp810 (trs)
open Found.Pnp904 (RecLoop)
open Found.Pnp906 (allB allB_true allB_false)

theorem halt_stay (xs : List (List Bool)) (q : List IIns) (h : Nat) (hn : inthI q h = none) :
    forall (n : Nat) (x : Nat -> List Bool), irun xs q n (Cfg.mk h x) = Cfg.mk h x
  | 0, _ => rfl
  | n + 1, x => by
    show irun xs q n (istep xs q (Cfg.mk h x)) = _
    have e : istep xs q (Cfg.mk h x) = Cfg.mk h x := by
      show Found.Pnp774.iexec xs (Cfg.mk h x) (inthI q h) = _
      rw [hn]; rfl
    rw [e]; exact halt_stay xs q h hn n x

theorem halt_one (xs : List (List Bool)) (q : List IIns) (o h h' : Nat) (hn : inthI q h = none) (hne : h = h' -> False)
    (x : Nat -> List Bool) (N N' : Nat) (y y' : Nat -> List Bool) (R : IRuns xs q N o x h y) (le : N <= N')
    (R' : IRuns xs q N' o x h' y') : False := by
  obtain ⟨k, hk⟩ := Found.Pnp765.le_ex N N' le
  have e1 := R'.1
  rw [hk, irun_add'] at e1
  have e2 : irun xs q N (Cfg.mk o x) = Cfg.mk h (irun xs q N (Cfg.mk o x)).regs := by
    rw [← R.1]
  rw [e2, halt_stay xs q h hn k] at e1
  exact hne e1

theorem halt_excl (xs : List (List Bool)) (q : List IIns) (o h h' : Nat) (hn : inthI q h = none)
    (hn' : inthI q h' = none) (hne : h = h' -> False) (x : Nat -> List Bool)
    (A : Exists fun N => Exists fun y => IRuns xs q N o x h y)
    (B : Exists fun N => Exists fun y => IRuns xs q N o x h' y) : False := by
  obtain ⟨N, y, R⟩ := A
  obtain ⟨N', y', R'⟩ := B
  cases Nat.lt_or_ge N N' with
  | inl lt => exact halt_one xs q o h h' hn hne x N N' y y' R (Nat.le_of_lt lt) R'
  | inr ge => exact halt_one xs q o h' h hn' (fun e => hne e.symm) x N' N y' y R' ge R

section
variable (xs : List (List Bool)) (q : List IIns) (o1 o2 o3 Acc Bad E K Kc : Nat)
  (pb ab : Bool) (fl : Nat -> Bool)
  (I2 : Nat -> (Nat -> List Bool) -> Prop) (I3 : (Nat -> List Bool) -> Prop)
  (s1a : forall x, pb = true -> Exists fun N => Exists fun y => IRuns xs q N o1 x o2 y /\ I2 0 y /\ y Kc = trs K)
  (s1b : forall x, (pb = true -> False) -> Exists fun N => Exists fun y => IRuns xs q N o1 x Bad y)
  (hK : forall t x x', I2 t x -> (forall i, Nat.beq i Kc = false -> x' i = x i) -> I2 t x')
  (s2a : forall t x, t < K -> I2 t x -> fl t = true ->
    Exists fun N => Exists fun y => IRuns xs q N (o2 + 1) x E y /\ I2 (t + 1) y /\ y Kc = x Kc)
  (s2b : forall t x, t < K -> I2 t x -> (fl t = true -> False) ->
    Exists fun N => Exists fun y => IRuns xs q N (o2 + 1) x Bad y)
  (s2c : forall x, I2 K x -> I3 x)
  (s3a : forall x, I3 x -> ab = true -> Exists fun N => Exists fun y => IRuns xs q N o3 x Acc y)
  (s3b : forall x, I3 x -> (ab = true -> False) -> Exists fun N => Exists fun y => IRuns xs q N o3 x Bad y)

include s1a s1b hK s2a s2b s2c s3a s3b in
theorem verify_iff (h : RecLoop q o2 Kc o3 E) (hA : inthI q Acc = none) (hB : inthI q Bad = none)
    (hne : Acc = Bad -> False) (x : Nat -> List Bool) :
    (Exists fun N => Exists fun y => IRuns xs q N o1 x Acc y) <->
      (pb = true /\ (forall r, r < K -> fl r = true) /\ ab = true) := by
  constructor
  · intro hacc
    have rej := fun hb => halt_excl xs q o1 Acc Bad hA hB hne x hacc
      (Found.Pnp907.check_rej xs q o1 o2 o3 Bad E K Kc (pb = true) (ab = true) fl I2 I3 s1a s1b hK s2a s2b s2c s3b h x hb)
    cases ep : pb with
    | false => exact False.elim (rej (Or.inl (fun hh => by rw [ep] at hh; cases hh)))
    | true =>
      cases ef : allB fl K with
      | false =>
        exact False.elim (rej (Or.inr (Or.inl ⟨ep, allB_false fl K ef⟩)))
      | true =>
        cases ea : ab with
        | false => exact False.elim (rej (Or.inr (Or.inr ⟨ep, allB_true fl K ef, fun hh => by rw [ea] at hh; cases hh⟩)))
        | true => exact ⟨rfl, allB_true fl K ef, rfl⟩
  · intro hh
    exact Found.Pnp907.check_acc xs q o1 o2 o3 Acc E K Kc (pb = true) (ab = true) fl I2 I3 s1a hK s2a s2c s3a h x
      hh.1 hh.2.1 hh.2.2

end

end Found.Pnp909

#print axioms Found.Pnp909.halt_stay
#print axioms Found.Pnp909.halt_one
#print axioms Found.Pnp909.halt_excl
#print axioms Found.Pnp909.verify_iff
