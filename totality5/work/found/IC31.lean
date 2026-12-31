/-
  T153 ((infinity,1)-categories), part 31. found/IC31 — function complexes,
  II (Joyal): if X is a quasi-category then so is Fun(K, X), for every
  simplicial set K (inside the classical point).  A horn of Fun(K, X) is a
  partial map on Lambda^(n+2)_k x K (IC30); composed with the retraction r it
  is a map on Lambda^2_1 x B ∪ Delta^2 x (Lambda^(n+2)_k x K) with
  B = Delta^(n+2) x K, which extends to Delta^2 x B (IC29); composing the
  extension with s x K fills the horn, because r s = id.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC30

namespace Found

namespace IC

open Simp

universe w

theorem pos_of_ne0 {x : Nat} (h : x ≠ 0) : 1 ≤ x :=
  match x, h with
  | 0, h => absurd rfl h
  | _ + 1, _ => Nat.succ_le_succ (Nat.zero_le _)

section funq

variable {K X : SSet.{w}} {n k : Nat} (hkN : k ≤ n + 2)

/-- (r x id) on simplices of Delta^2 x (Delta^(n+2) x K) -/
def rpt {q : Nat} (z : ((SProd (Simp.{w} 2) (SProd (Simp.{w} (n + 2)) K)).obj (q : Nat)).car) :
    ((SProd (Simp.{w} (n + 2)) K).obj (q : Nat)).car :=
  (⟨rD k hkN z.1.down z.2.1.down⟩, z.2.2)

include hkN in
theorem rpt_in (hk0 : 0 < k) (hk : k < n + 2) {q : Nat}
    (z : ((SProd (Simp.{w} 2) (SProd (Simp.{w} (n + 2)) K)).obj (q : Nat)).car) (hz : (LA (AH K n k)).P q z) :
    (AH K n k).P q (rpt hkN z) :=
  match hz with
  | .inl (.inl h0) => ⟨0, Nat.zero_le _, fun e => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hk0 (Nat.le_of_eq e.symm)),
      fun r hr e => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hk0
        (Nat.le_trans (Rf_ge_k hkN _ (pos_of_ne0 (h0 r hr))) (Nat.le_of_eq e)))⟩
  | .inl (.inr h2) => ⟨n + 2, Nat.le_refl _, fun e => ne_of_lt' hk e.symm,
      fun r hr e => Nat.lt_irrefl k (Nat.lt_of_lt_of_le hk (Nat.le_trans (Nat.le_of_eq e.symm)
        (Rf_le_k _ (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (z.1.down.bound r hr) (h2 r hr))))))⟩
  | .inr ⟨i, hi, hik, hm⟩ => ⟨i, hi, hik, fun r hr e =>
      (Rf_cases hkN (z.1.down.f r) (z.2.1.down.bound r hr)).elim (fun e' => hm r hr (e'.symm.trans e))
        (fun e' => hik (e.symm.trans e'))⟩

/-- the horn, pulled back along r x id -/
def hornR (Kw : ClW.{w}) (hk0 : 0 < k) (hk : k < n + 2) (h : Horn (FunS K X) n k) : PMap (LA (AH K n k)) X where
  app q z hz := (hornMap Kw h).app q (rpt hkN z) (rpt_in hkN hk0 hk z hz)
  app_eqv q {z z'} e _ _ := (hornMap Kw h).app_eqv q (z := rpt hkN z) (z' := rpt hkN z')
    ⟨fun r hr => by
      show Rf (n + 2) k (z.1.down.f r) (z.2.1.down.f r) = Rf (n + 2) k (z'.1.down.f r) (z'.2.1.down.f r)
      rw [e.1 r hr, e.2.1 r hr], e.2.2⟩ _ _
  nat {q' _} g z hz := (X.obj _).trans ((hornMap Kw h).app_eqv q'
      (z := rpt hkN (mp (SProd (Simp.{w} 2) (SProd (Simp.{w} (n + 2)) K)) g z))
      (z' := mp (SProd (Simp.{w} (n + 2)) K) g (rpt hkN z)) ⟨fun _ _ => rfl, (K.obj _).refl _⟩ _ _)
    ((hornMap Kw h).nat g (rpt hkN z) (rpt_in hkN hk0 hk z hz))

end funq

/-- Joyal: function complexes into a quasi-category are quasi-categories -/
theorem fun_quasi (Kw : ClW.{w}) (Kc : CP.Classical') {K X : SSet.{w}} (hQ : Quasi X) : Quasi (FunS K X) :=
  fun n k hk0 hk h => match k, hk0, hk, h with
  | 0, hk0, _, _ => absurd hk0 (Nat.lt_irrefl 0)
  | k' + 1, hk0, hk, h =>
    have hkN : k' + 1 ≤ n + 2 := Nat.le_of_lt hk
    match lam_ext Kw Kc hQ (AH K n (k' + 1)) (hornR hkN Kw hk0 hk h) with
    | ⟨Φ, hΦ⟩ => ⟨{
        app := fun q z => Φ.app q (⟨dComp z.1.down (uD k' k' (n + 2))⟩, z)
        app_eqv := fun q {_ _} e => Φ.app_eqv q ⟨fun r hr => congrArg (uW k' k') (e.1 r hr), e⟩
        nat := fun {_ _} g z => (X.obj _).trans
          (Φ.app_eqv _ ⟨fun _ _ => rfl, ⟨fun _ _ => rfl, (K.obj _).refl _⟩⟩)
          (Φ.nat g (⟨dComp z.1.down (uD k' k' (n + 2))⟩, z)) },
      fun i hi hik q z =>
        have hLA : (LA (AH K n (k' + 1))).P q (⟨dComp (dComp z.1.down (face (n + 1) i)) (uD k' k' (n + 2))⟩,
            (⟨dComp z.1.down (face (n + 1) i)⟩, z.2)) := .inr ⟨i, hi, hik, fun r _ => sk_ne i (z.1.down.f r)⟩
        (X.obj _).trans (hΦ q _ hLA)
          (canH_unique h (hornMap_spec Kw h _ (rpt_in hkN hk0 hk _ hLA))
            ⟨i, z.1.down, hi, hik, fun r hr => rs_id ((face (n + 1) i).bound _ (z.1.down.bound r hr)),
              (X.obj _).refl _⟩)⟩

end IC

end Found

#print axioms Found.IC.rpt_in
#print axioms Found.IC.hornR
#print axioms Found.IC.fun_quasi
#print axioms Found.IC.pos_of_ne0
