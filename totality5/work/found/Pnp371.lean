/-
  T330 piece 371. found/Pnp371 -- the decoder needs only the answer bits (route W, algorithmic
  side: thirty-fourth piece toward satisfiability of bounded-depth circuits).

  dec2 is the decoder of Pnp361 whose side information per block is the position list S and the
  answer bits; it rebuilds the answers as zipB (pick t S) bits from the term t it finds. For a chain
  whose blocks list their variables in path order (Pnp370.PB) this is exactly the decoder fed the
  full answers, so it returns the state with all answers and all block variables (dec2_okL), and
  two restriction vectors with the same code vector and the same bit information are equal
  (code_inj2).
    * zipB, snds, zip_fs, info2;
    * dec2, gin1, gin2, dec2_fin, dec2_congr, dec2_cons;
    * dec2_okL, dec2_rho, code_inj2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp370

namespace Found.Pnp371

open Found.Pnp329 (beq_eq)
open Found.Pnp335 (Ext)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (falsT vs Asg)
open Found.Pnp344 (updL)
open Found.Pnp349 (firstNF firstNF_find)
open Found.Pnp351 (updL_out)
open Found.Pnp352 (memB clr mem_of_memB memB_of_mem)
open Found.Pnp353 (pick)
open Found.Pnp357 (updL_congr firstNF_congr clr_congr)
open Found.Pnp358 (sig sig_mem)
open Found.Pnp359 (ext_updL_free)
open Found.Pnp360 (step_find step_next)
open Found.Pnp361 (splitAt splitAt_find updL_app)
open Found.Pnp362 (Blocks sigs pis allB sigs_allB)
open Found.Pnp363 (ChainL chainL_free chainL_pis sig_notF0)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get vecFrom vec_get vec_ext trunc code_none)
open Found.Pnp370 (PB)

/-- Pair the variables with the bits. -/
def zipB : List Nat -> List Bool -> List (Nat × Bool)
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | v :: B, b :: bs => (v, b) :: zipB B bs

/-- The answer bits. -/
def snds : List (Nat × Bool) -> List Bool
  | [] => []
  | x :: p => x.2 :: snds p

theorem zip_fs : forall p : List (Nat × Bool), zipB (fsts p) (snds p) = p
  | [] => rfl
  | (v, b) :: p => congrArg (List.cons (v, b)) (zip_fs p)

/-- The bit side information. -/
def info2 : Blocks -> List (List Nat × List Bool)
  | [] => []
  | (_, S, pi) :: bs => (S, snds pi) :: info2 bs

/-- The decoder reading positions and bits. -/
def dec2 : DNF -> (Nat -> Option Bool) -> List (List Nat × List Bool) ->
    (Nat -> Option Bool) × List Nat
  | _, r, [] => (r, [])
  | D, r, (S, bits) :: I => match firstNF r D with
    | none => (r, [])
    | some i => match splitAt D i with
      | none => (r, [])
      | some (t, D2) =>
        ((dec2 D2 (updL (clr r (pick t S)) (zipB (pick t S) bits)) I).1,
          pick t S ++ (dec2 D2 (updL (clr r (pick t S)) (zipB (pick t S) bits)) I).2)

def gin2 (r : Nat -> Option Bool) (S : List Nat) (bits : List Bool)
    (I : List (List Nat × List Bool)) : Option (Term × DNF) -> (Nat -> Option Bool) × List Nat
  | none => (r, [])
  | some (t, D2) =>
    ((dec2 D2 (updL (clr r (pick t S)) (zipB (pick t S) bits)) I).1,
      pick t S ++ (dec2 D2 (updL (clr r (pick t S)) (zipB (pick t S) bits)) I).2)

def gin1 (D : DNF) (r : Nat -> Option Bool) (S : List Nat) (bits : List Bool)
    (I : List (List Nat × List Bool)) : Option Nat -> (Nat -> Option Bool) × List Nat
  | none => (r, [])
  | some i => gin2 r S bits I (splitAt D i)

theorem dec2_fin (D : DNF) (r : Nat -> Option Bool) (S : List Nat) (bits : List Bool)
    (I : List (List Nat × List Bool)) :
    dec2 D r ((S, bits) :: I) = gin1 D r S bits I (firstNF r D) := by
  show (match firstNF r D with
    | none => (r, [])
    | some i => match splitAt D i with
      | none => (r, [])
      | some (t, D2) =>
        ((dec2 D2 (updL (clr r (pick t S)) (zipB (pick t S) bits)) I).1,
          pick t S ++ (dec2 D2 (updL (clr r (pick t S)) (zipB (pick t S) bits)) I).2)) =
    gin1 D r S bits I (firstNF r D)
  cases firstNF r D with
  | none => rfl
  | some i =>
    show (match splitAt D i with
      | none => (r, [])
      | some (t, D2) =>
        ((dec2 D2 (updL (clr r (pick t S)) (zipB (pick t S) bits)) I).1,
          pick t S ++ (dec2 D2 (updL (clr r (pick t S)) (zipB (pick t S) bits)) I).2)) =
      gin2 r S bits I (splitAt D i)
    cases splitAt D i with
    | none => rfl
    | some p => rfl

theorem dec2_congr : forall (I : List (List Nat × List Bool)) (D : DNF)
    (r r' : Nat -> Option Bool), (forall w, r w = r' w) ->
    (forall w, (dec2 D r I).1 w = (dec2 D r' I).1 w) /\ (dec2 D r I).2 = (dec2 D r' I).2
  | [], _, _, _, h => And.intro h rfl
  | (S, bits) :: I, D, r, r', h => by
    rw [dec2_fin D r S bits I, dec2_fin D r' S bits I, firstNF_congr r r' h D]
    cases firstNF r' D with
    | none => exact And.intro h rfl
    | some i =>
      show (forall w, (gin2 r S bits I (splitAt D i)).1 w = (gin2 r' S bits I (splitAt D i)).1 w) /\
        (gin2 r S bits I (splitAt D i)).2 = (gin2 r' S bits I (splitAt D i)).2
      cases splitAt D i with
      | none => exact And.intro h rfl
      | some p =>
        have ih := dec2_congr I p.2 (updL (clr r (pick p.1 S)) (zipB (pick p.1 S) bits))
          (updL (clr r' (pick p.1 S)) (zipB (pick p.1 S) bits))
          (updL_congr _ _ _ (clr_congr r r' h (pick p.1 S)))
        refine And.intro ih.1 ?_
        show pick p.1 S ++ (dec2 p.2 (updL (clr r (pick p.1 S)) (zipB (pick p.1 S) bits)) I).2 =
          pick p.1 S ++ (dec2 p.2 (updL (clr r' (pick p.1 S)) (zipB (pick p.1 S) bits)) I).2
        rw [ih.2]

theorem dec2_cons (D1 D2 : DNF) (t : Term) (r : Nat -> Option Bool) (S : List Nat)
    (bits : List Bool) (I : List (List Nat × List Bool))
    (hf : firstNF r (D1 ++ t :: D2) = some D1.length) :
    dec2 (D1 ++ t :: D2) r ((S, bits) :: I) =
      ((dec2 D2 (updL (clr r (pick t S)) (zipB (pick t S) bits)) I).1,
        pick t S ++ (dec2 D2 (updL (clr r (pick t S)) (zipB (pick t S) bits)) I).2) := by
  rw [dec2_fin, hf]
  show gin2 r S bits I (splitAt (D1 ++ t :: D2) D1.length) = _
  rw [splitAt_find t D2 D1]
  rfl

theorem dec2_okL : forall (bs : Blocks) (D : DNF) (a : Nat -> Option Bool), ChainL D a bs -> PB bs ->
    (forall w, (dec2 D (updL a (sigs bs)) (info2 bs)).1 w = updL a (pis bs) w) /\
    (dec2 D (updL a (sigs bs)) (info2 bs)).2 = allB bs
  | [], _, _, _, _ => And.intro (fun _ => rfl) rfl
  | (t, S, pi) :: bs, D, a, hc, hpb => by
    obtain ⟨D1, D2, hD, hD1, hct, hf, hB, hpiB, hBpi, hcov, hrest⟩ := hc
    have hpb' : pick t S = fsts pi /\ (pi = [] -> False) /\ PB bs := hpb
    have hzip : zipB (pick t S) (snds pi) = pi := by rw [hpb'.1]; exact zip_fs pi
    have hq : forall x, x ∈ sigs bs -> updL a pi x.1 = none := fun x hx =>
      chainL_free bs D2 (updL a pi) hrest x.1 (sigs_allB bs x hx)
    have hfind : firstNF (updL (updL a (sig t (pick t S))) (sigs bs)) (D1 ++ t :: D2)
        = some D1.length := by
      cases hcov with
      | inl hcv => exact step_find a t (pick t S) pi (sigs bs) hB hpiB hBpi hq hct hf hcv D1 D2 hD1
      | inr hnil =>
        have hs : sigs bs = [] := by rw [hnil]; rfl
        rw [hs]
        exact firstNF_find a _
          (ext_updL_free a (sig t (pick t S)) a (fun _ _ h => h)
            (fun x hx => hB x.1 (sig_mem t (pick t S) x hx).1))
          t D2 (sig_notF0 a t (pick t S) hct hf) D1 hD1
    have hnext := step_next a t (pick t S) pi (sigs bs) hBpi hq
    have ih := dec2_okL bs D2 (updL a pi) hrest hpb'.2.2
    have hc2 := dec2_congr (info2 bs) D2
      (updL (clr (updL (updL a (sig t (pick t S))) (sigs bs)) (pick t S)) pi)
      (updL (updL a pi) (sigs bs)) hnext
    show (forall w, (dec2 D (updL a (sig t (pick t S) ++ sigs bs)) ((S, snds pi) :: info2 bs)).1 w =
        updL a (pi ++ pis bs) w) /\
      (dec2 D (updL a (sig t (pick t S) ++ sigs bs)) ((S, snds pi) :: info2 bs)).2 =
        pick t S ++ allB bs
    rw [updL_app (sig t (pick t S)) (sigs bs) a, updL_app pi (pis bs) a, hD,
      dec2_cons D1 D2 t _ S (snds pi) (info2 bs) hfind, hzip]
    refine And.intro (fun w => ?_) ?_
    · exact (hc2.1 w).trans (ih.1 w)
    · show pick t S ++ _ = pick t S ++ allB bs
      rw [hc2.2, ih.2]

theorem dec2_rho (bs : Blocks) (D : DNF) (a : Nat -> Option Bool) (hc : ChainL D a bs) (hpb : PB bs) :
    forall w, clr (dec2 D (updL a (sigs bs)) (info2 bs)).1 (dec2 D (updL a (sigs bs)) (info2 bs)).2 w
      = a w := by
  intro w
  have ok := dec2_okL bs D a hc hpb
  rw [ok.2, clr_congr _ (updL a (pis bs)) ok.1 (allB bs) w]
  show (match memB w (allB bs) with
    | true => none
    | false => updL a (pis bs) w) = a w
  cases e : memB w (allB bs) with
  | true => exact (chainL_free bs D a hc w (mem_of_memB w (allB bs) e)).symm
  | false =>
    refine updL_out w (pis bs) a (fun x hx => ?_)
    cases eb : Nat.beq w x.1 with
    | false => rfl
    | true =>
      have h1 : w ∈ allB bs := by rw [beq_eq w x.1 eb]; exact chainL_pis bs D a hc x hx
      rw [memB_of_mem w (allB bs) h1] at e; cases e

/-- Same code vector and same bit information give the same restriction. -/
theorem code_inj2 (D : DNF) (n : Nat) (v1 v2 : List (Option Bool)) (h1 : v1.length = n)
    (h2 : v2.length = n) (bs1 bs2 : Blocks) (c1 : ChainL D (get v1) bs1) (c2 : ChainL D (get v2) bs2)
    (p1 : PB bs1) (p2 : PB bs2)
    (hB1 : forall u, u ∈ allB bs1 -> u < n) (hB2 : forall u, u ∈ allB bs2 -> u < n)
    (hi : info2 bs1 = info2 bs2)
    (hc : vecFrom (updL (get v1) (sigs bs1)) 0 n = vecFrom (updL (get v2) (sigs bs2)) 0 n) :
    v1 = v2 := by
  have e1 := trunc _ n (code_none v1 n h1 bs1 hB1)
  have e2 := trunc _ n (code_none v2 n h2 bs2 hB2)
  have hcode : forall w, updL (get v1) (sigs bs1) w = updL (get v2) (sigs bs2) w := fun w => by
    rw [← e1 w, ← e2 w, hc]
  have hd := dec2_congr (info2 bs2) D _ _ hcode
  have hpt : forall w, get v1 w = get v2 w := fun w => by
    rw [← dec2_rho bs1 D (get v1) c1 p1 w, ← dec2_rho bs2 D (get v2) c2 p2 w, hi]
    rw [hd.2]
    exact clr_congr _ _ hd.1 _ w
  rw [← vec_get v1, ← vec_get v2, h1, h2]
  exact vec_ext _ _ n 0 (fun i _ => hpt i)

end Found.Pnp371

#print axioms Found.Pnp371.zip_fs
#print axioms Found.Pnp371.dec2_fin
#print axioms Found.Pnp371.dec2_congr
#print axioms Found.Pnp371.dec2_cons
#print axioms Found.Pnp371.dec2_okL
#print axioms Found.Pnp371.dec2_rho
#print axioms Found.Pnp371.code_inj2
