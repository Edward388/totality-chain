/-
  ns/StepZeroExt.lean — T37 (goal G795b-j): the Galerkin Step hypothesis only on the modes of the list.
  A system that satisfies Step only for r ∈ l (e.g. the low-mode part on l.filter (lowB Rc)) is extended by 0 off
  the list (extT; membership given by a Boolean test memb with memb r = true ↔ r ∈ l, no decidability axiom).
  Off the list Step 0 0 0 holds, and every quantity of the chain (lsum over l, Nl, Zs, As, Bs, En, Q) only reads
  values on l, so the existing theorems apply to the extension unchanged.
    lsum_congr_mem   f = g on l  ⇒  lsum f l = lsum g l
    nl_ext           Nl over l of the extension = Nl of the original
    step_ext         Step on l  ⇒  Step of the extension everywhere
    h2_large_le_mem  H2LargeLe.h2_large_le with Step assumed only on l
    energy_upto_mem  WindowEnergy.energy_upto with Step assumed only on l
  Lean 4 core plus ns/H2LargeLe, ns/WindowEnergy.
-/
import ns.H2LargeLe
import ns.WindowEnergy

namespace StepZeroExt
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale EnstStep

section Basic
variable {R : Type} (K : CRing R) {I : Type}

/-- the extension by 0 off the modes with memb r = false -/
def extT (memb : I → Bool) (a : Nat → I → V3 R) (t : Nat) (r : I) : V3 R :=
  match memb r with
  | true => a t r
  | false => ⟨K.zero, K.zero, K.zero⟩

theorem lsum_congr_mem (f g : I → R) : ∀ l : List I, (∀ r, r ∈ l → f r = g r) → lsum K f l = lsum K g l
  | [] => fun _ => rfl
  | x :: l => fun h => by
    show K.add (f x) (lsum K f l) = K.add (g x) (lsum K g l)
    rw [h x (List.Mem.head _), lsum_congr_mem f g l (fun r hr => h r (List.Mem.tail _ hr))]

theorem extT_eq (memb : I → Bool) (l : List I) (hm : ∀ r, r ∈ l → memb r = true) (a : Nat → I → V3 R)
    (t : Nat) (r : I) (hr : r ∈ l) : extT K memb a t r = a t r := by
  unfold extT; rw [hm r hr]

theorem nl_ext (memb : I → Bool) (l : List I) (hm : ∀ r, r ∈ l → memb r = true) (δ : I → I → I → R) (ι : R)
    (k : I → V3 R) (a : Nat → I → V3 R) (t : Nat) (r : I) :
    Nl K l δ ι k (extT K memb a t) (extT K memb a t) r = Nl K l δ ι k (a t) (a t) r := by
  have hc : ∀ p q, p ∈ l → coef K δ ι k (extT K memb a t) p q r = coef K δ ι k (a t) p q r := fun p q hp => by
    unfold coef; rw [extT_eq K memb l hm a t p hp]
  have e : ∀ sel : V3 R → R,
      lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k (extT K memb a t) p q r) (sel (extT K memb a t q))) l) l
        = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k (a t) p q r) (sel (a t q))) l) l := fun sel =>
    lsum_congr_mem K _ _ l (fun p hp => lsum_congr_mem K _ _ l (fun q hq => by
      rw [hc p q hp, extT_eq K memb l hm a t q hq]))
  unfold Nl
  rw [e V3.x, e V3.y, e V3.z]

theorem step_zero (h ν w : R) : Step K h ν w ⟨K.zero, K.zero, K.zero⟩ ⟨K.zero, K.zero, K.zero⟩ ⟨K.zero, K.zero, K.zero⟩ := by
  have e : StepC K h ν w K.zero K.zero K.zero := by unfold StepC; lib_ring
  exact ⟨e, e, e⟩

theorem step_ext (memb : I → Bool) (l : List I) (hm' : ∀ r, memb r = true → r ∈ l) (h ν : R) (w : I → R)
    (a N : Nat → I → V3 R) (hs : ∀ t r, r ∈ l → Step K h ν (w r) (a (t + 1) r) (a t r) (N t r)) :
    ∀ t r, Step K h ν (w r) (extT K memb a (t + 1) r) (extT K memb a t r) (extT K memb N t r) := by
  intro t r
  unfold extT
  cases e : memb r with
  | true => exact hs t r (hm' r e)
  | false => exact step_zero K h ν (w r)

theorem le_congr (P : Cone K) {x x' y y' : R} (e1 : x = x') (e2 : y = y') (h : Le K P x y) : Le K P x' y' := by
  rw [← e1, ← e2]; exact h

theorem en_congr (ν h ε : R) (A A' B B' : Nat → R) (s : Nat) (hA : A s = A' s) (hB : B s = B' s) :
    H2Linear.En K ν h ε A B s = H2Linear.En K ν h ε A' B' s := by
  unfold H2Linear.En; rw [hA, hB]

end Basic

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **H2LargeLe.h2_large_le with the Step hypothesis only on the modes of the list** -/
theorem h2_large_le_mem (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2) (Rc t0 : Nat) (hRM : Rc ≤ Mm + 1)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN0 : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (memb : I → Bool) (hm : ∀ r, r ∈ l → memb r = true) (hm' : ∀ r, memb r = true → r ∈ l)
    (hs : ∀ t r, r ∈ l → Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (n : Nat) (budget : Le K O.toCone (K.add (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz a) (EnstGalerkin.As K l kz a) 0)
      (K.mul (castN K n) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb)))))
      (K.mul ν Zb))
    (e D1 D2 D3 : R) (he : O.nn e) (hD1 : O.nn D1) (hD2 : O.nn D2) (hD3 : O.nn D3)
    (H1 : Le K O.toCone (K.mul (AgmonAbsorb.c3 K (castN K 16)) (AgmonAbsorb.q5 K Zb))
      (K.mul (AgmonAbsorb.c3 K (castN K 9)) (K.mul (RootYoung.four K) (K.mul (AgmonAbsorb.c3 K e) D1))))
    (H2 : Le K O.toCone (K.mul (castN K 16) (AgmonAbsorb.q5 K Zb))
      (K.mul (castN K 9) (K.mul (RootYoung.four K) (K.mul (AgmonAbsorb.c3 K e) D2))))
    (H3 : Le K O.toCone (AgmonAbsorb.c3 K Zb) (K.mul (RootYoung.four K) (K.mul e D3)))
    (hε : Le K O.toCone (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
      (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))) (K.mul ν ν))
    (t : Nat) (ht : t ≤ n) :
    Le K O.toCone (EnstGalerkin.Zs K l kz a t) Zb ∧
    Le K O.toCone (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e)))))
        (fun s => ForceAbsorb.As K kz l (a s)) (fun s => ForceAbsorb.Bs K kz l (a s)) t)
      (K.add (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e)))))
        (fun s => ForceAbsorb.As K kz l (a s)) (fun s => ForceAbsorb.Bs K kz l (a s)) 0)
        (K.mul (castN K t) (K.mul h (K.mul (K.mul ι ι)
          (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108))
              (K.add D1 (K.mul (AgmonAbsorb.c3 K (castN K 2)) (K.mul Zb Zb))))
            (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add D2 (K.mul (castN K 2) D3)))))))) := by
  have ea : ∀ s r, r ∈ l → extT K memb a s r = a s r := fun s r hr => extT_eq K memb l hm a s r hr
  have eN : ∀ s r, r ∈ l → extT K memb N s r = N s r := fun s r hr => extT_eq K memb l hm N s r hr
  have eZs : ∀ s, EnstGalerkin.Zs K l kz a s = EnstGalerkin.Zs K l kz (extT K memb a) s := fun s => by
    unfold EnstGalerkin.Zs; exact lsum_congr_mem K _ _ l (fun r hr => by rw [ea s r hr])
  have eAs : ∀ s, EnstGalerkin.As K l kz a s = EnstGalerkin.As K l kz (extT K memb a) s := fun s => by
    unfold EnstGalerkin.As; exact lsum_congr_mem K _ _ l (fun r hr => by rw [ea s r hr])
  have eFA : ∀ s, ForceAbsorb.As K kz l (a s) = ForceAbsorb.As K kz l (extT K memb a s) := fun s => by
    unfold ForceAbsorb.As; exact lsum_congr_mem K _ _ l (fun r hr => by rw [ea s r hr])
  have eFB : ∀ s, ForceAbsorb.Bs K kz l (a s) = ForceAbsorb.Bs K kz l (extT K memb a s) := fun s => by
    unfold ForceAbsorb.Bs; exact lsum_congr_mem K _ _ l (fun r hr => by rw [ea s r hr])
  have eNl : ∀ s r, Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r
      = Nl K l (TriadSparse.delta K kz) ι (kv K kz) (extT K memb a s) (extT K memb a s) r := fun s r =>
    (nl_ext K memb l hm (TriadSparse.delta K kz) ι (kv K kz) a s r).symm
  have hN0' : ∀ s, Le K O.toCone (lsum K (fun r => dot3 K (extT K memb N s r) (extT K memb N s r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (extT K memb a s) (extT K memb a s) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (extT K memb a s) (extT K memb a s) r)) l) := fun s =>
    le_congr K O.toCone (lsum_congr_mem K _ _ l (fun r hr => by rw [eN s r hr]))
      (lsum_congr_mem K _ _ l (fun r _ => by rw [eNl s r])) (hN0 s)
  have hN' : ∀ s, Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (extT K memb N s r) (extT K memb N s r))) l)
      (lsum K (fun r => K.mul (wt K kz r)
        (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (extT K memb a s) (extT K memb a s) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (extT K memb a s) (extT K memb a s) r))) l) := fun s =>
    le_congr K O.toCone (lsum_congr_mem K _ _ l (fun r hr => by rw [eN s r hr]))
      (lsum_congr_mem K _ _ l (fun r _ => by rw [eNl s r])) (hN s)
  have budget' : Le K O.toCone (K.add (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz (extT K memb a))
      (EnstGalerkin.As K l kz (extT K memb a)) 0)
      (K.mul (castN K n) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb)))))
      (K.mul ν Zb) :=
    le_congr K O.toCone (by unfold EnstGlobal.Q; rw [eZs 0, eAs 0]) rfl budget
  have r := H2LargeLe.h2_large_le K O inv mul_inv h10 l kz hd h1 Mm hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb
    (extT K memb a) (extT K memb N) hN0' hN' (step_ext K memb l hm' h ν (wt K kz) a N hs) choice n budget'
    e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε t ht
  have eEn : ∀ ε s, H2Linear.En K ν h ε (fun s => ForceAbsorb.As K kz l (a s)) (fun s => ForceAbsorb.Bs K kz l (a s)) s
      = H2Linear.En K ν h ε (fun s => ForceAbsorb.As K kz l (extT K memb a s))
          (fun s => ForceAbsorb.Bs K kz l (extT K memb a s)) s := fun ε s =>
    en_congr K ν h ε _ _ _ _ s (eFA s) (eFB s)
  exact ⟨le_congr K O.toCone (eZs t).symm rfl r.1,
    le_congr K O.toCone (eEn _ t).symm (by rw [eEn _ 0]) r.2⟩

include mul_inv h10 in
/-- **WindowEnergy.energy_upto with the Step hypothesis only on the modes of the list** -/
theorem energy_upto_mem (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2) (Rc t0 : Nat) (hRM : Rc ≤ Mm + 1)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN0 : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (memb : I → Bool) (hm : ∀ r, r ∈ l → memb r = true) (hm' : ∀ r, memb r = true → r ∈ l)
    (hs : ∀ t r, r ∈ l → Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (n : Nat) (Qmax : R)
    (hQ : ∀ k, Le K O.toCone (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz a) (EnstGalerkin.As K l kz a) (n * k)) Qmax)
    (hbud : Le K O.toCone (K.add Qmax
      (K.mul (castN K n) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb)))))
      (K.mul ν Zb))
    (e D1 D2 D3 : R) (he : O.nn e) (hD1 : O.nn D1) (hD2 : O.nn D2) (hD3 : O.nn D3)
    (H1 : Le K O.toCone (K.mul (AgmonAbsorb.c3 K (castN K 16)) (AgmonAbsorb.q5 K Zb))
      (K.mul (AgmonAbsorb.c3 K (castN K 9)) (K.mul (RootYoung.four K) (K.mul (AgmonAbsorb.c3 K e) D1))))
    (H2 : Le K O.toCone (K.mul (castN K 16) (AgmonAbsorb.q5 K Zb))
      (K.mul (castN K 9) (K.mul (RootYoung.four K) (K.mul (AgmonAbsorb.c3 K e) D2))))
    (H3 : Le K O.toCone (AgmonAbsorb.c3 K Zb) (K.mul (RootYoung.four K) (K.mul e D3)))
    (hε : Le K O.toCone (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
      (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))) (K.mul ν ν))
    (K' : Nat) :
    ∀ j, j ≤ K' → Le K O.toCone (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e)))))
        (fun s => ForceAbsorb.As K kz l (a s)) (fun s => ForceAbsorb.Bs K kz l (a s)) (n * j))
      (K.add (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e)))))
        (fun s => ForceAbsorb.As K kz l (a s)) (fun s => ForceAbsorb.Bs K kz l (a s)) (n * 0)) (K.mul (castN K j) (K.mul (castN K n) (K.mul h (K.mul (K.mul ι ι)
          (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108))
              (K.add D1 (K.mul (AgmonAbsorb.c3 K (castN K 2)) (K.mul Zb Zb))))
            (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add D2 (K.mul (castN K 2) D3))))))))) := by
  have ea : ∀ s r, r ∈ l → extT K memb a s r = a s r := fun s r hr => extT_eq K memb l hm a s r hr
  have eN : ∀ s r, r ∈ l → extT K memb N s r = N s r := fun s r hr => extT_eq K memb l hm N s r hr
  have eZs : ∀ s, EnstGalerkin.Zs K l kz a s = EnstGalerkin.Zs K l kz (extT K memb a) s := fun s => by
    unfold EnstGalerkin.Zs; exact lsum_congr_mem K _ _ l (fun r hr => by rw [ea s r hr])
  have eAs : ∀ s, EnstGalerkin.As K l kz a s = EnstGalerkin.As K l kz (extT K memb a) s := fun s => by
    unfold EnstGalerkin.As; exact lsum_congr_mem K _ _ l (fun r hr => by rw [ea s r hr])
  have eFA : ∀ s, ForceAbsorb.As K kz l (a s) = ForceAbsorb.As K kz l (extT K memb a s) := fun s => by
    unfold ForceAbsorb.As; exact lsum_congr_mem K _ _ l (fun r hr => by rw [ea s r hr])
  have eFB : ∀ s, ForceAbsorb.Bs K kz l (a s) = ForceAbsorb.Bs K kz l (extT K memb a s) := fun s => by
    unfold ForceAbsorb.Bs; exact lsum_congr_mem K _ _ l (fun r hr => by rw [ea s r hr])
  have eNl : ∀ s r, Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r
      = Nl K l (TriadSparse.delta K kz) ι (kv K kz) (extT K memb a s) (extT K memb a s) r := fun s r =>
    (nl_ext K memb l hm (TriadSparse.delta K kz) ι (kv K kz) a s r).symm
  have hN0' : ∀ s, Le K O.toCone (lsum K (fun r => dot3 K (extT K memb N s r) (extT K memb N s r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (extT K memb a s) (extT K memb a s) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (extT K memb a s) (extT K memb a s) r)) l) := fun s =>
    le_congr K O.toCone (lsum_congr_mem K _ _ l (fun r hr => by rw [eN s r hr]))
      (lsum_congr_mem K _ _ l (fun r _ => by rw [eNl s r])) (hN0 s)
  have hN' : ∀ s, Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (extT K memb N s r) (extT K memb N s r))) l)
      (lsum K (fun r => K.mul (wt K kz r)
        (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (extT K memb a s) (extT K memb a s) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (extT K memb a s) (extT K memb a s) r))) l) := fun s =>
    le_congr K O.toCone (lsum_congr_mem K _ _ l (fun r hr => by rw [eN s r hr]))
      (lsum_congr_mem K _ _ l (fun r _ => by rw [eNl s r])) (hN s)
  have hQ' : ∀ k, Le K O.toCone (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz (extT K memb a))
      (EnstGalerkin.As K l kz (extT K memb a)) (n * k)) Qmax := fun k =>
    le_congr K O.toCone (by unfold EnstGlobal.Q; rw [eZs (n * k), eAs (n * k)]) rfl (hQ k)
  have r := WindowEnergy.energy_upto K O inv mul_inv h10 l kz hd h1 Mm hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb
    (extT K memb a) (extT K memb N) hN0' hN' (step_ext K memb l hm' h ν (wt K kz) a N hs) choice n Qmax hQ' hbud
    e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε K'
  have eEn : ∀ ε s, H2Linear.En K ν h ε (fun s => ForceAbsorb.As K kz l (a s)) (fun s => ForceAbsorb.Bs K kz l (a s)) s
      = H2Linear.En K ν h ε (fun s => ForceAbsorb.As K kz l (extT K memb a s))
          (fun s => ForceAbsorb.Bs K kz l (extT K memb a s)) s := fun ε s =>
    en_congr K ν h ε _ _ _ _ s (eFA s) (eFB s)
  exact fun j hj => le_congr K O.toCone (eEn _ (n * j)).symm (by rw [eEn _ (n * 0)]) (r j hj)

end Gen

end StepZeroExt

#print axioms StepZeroExt.lsum_congr_mem
#print axioms StepZeroExt.extT_eq
#print axioms StepZeroExt.nl_ext
#print axioms StepZeroExt.step_zero
#print axioms StepZeroExt.step_ext
#print axioms StepZeroExt.le_congr
#print axioms StepZeroExt.en_congr
#print axioms StepZeroExt.h2_large_le_mem
#print axioms StepZeroExt.energy_upto_mem
