module

public import TreeCount.Source

@[expose] public section

open Finset
namespace TreeChildCount

/-- Eight local records per wire, irrespective of its input flag or truth table. -/
theorem source_card (n : ℕ) : Fintype.card (SourceVertex n) = n * 8 := by
  simp [SourceVertex, Fintype.card_prod]

variable {n : ℕ} (C : Circuit n)

private lemma deterministic {x : InputBits C} {y z : Fin n → Bool}
    (hy : evaluates C x y) (hz : evaluates C x z) : y = z := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have a := hy.2 i
    have b := hz.2 i
    by_cases hi : C.input i = true
    · rw [dite_eq_left hi] at a b
      exact a.trans b.symm
    · rw [dite_eq_right hi] at a b
      have hp := C.property i hi
      rw [a,b,ih _ hp.1,ih _ hp.2]

private def recordOf (y : Fin n → Bool) (i : Fin n) : SourceVertex n :=
  (i, y i, if C.input i then (false,false) else (y (C.left i), y (C.right i)))

private lemma legal {x : InputBits C} {y : Fin n → Bool} (hy : evaluates C x y)
    (i j : Fin n) : obeys C (recordOf C y i) (recordOf C y j) := by
  refine ⟨fun h => show y i = true from (congrArg y h).trans hy.1, ?_⟩
  have a := hy.2 i
  by_cases hi : C.input i = true
  · simp [recordOf,hi]
  · rw [dite_eq_right hi] at a
    simp only [recordOf, hi, a]
    exact ⟨rfl, fun h => congrArg y h, fun h => congrArg y h⟩

private lemma encode {x : InputBits C} {y : Fin n → Bool} (hy : evaluates C x y) :
    (conflict C).IsIndepSet (↑(univ.image (recordOf C y)) : Set (SourceVertex n)) ∧
      #(univ.image (recordOf C y)) = n := by
  constructor
  · intro a ha b hb hne hadj
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rcases hadj.2 with (h | h) | (h | h)
    · exact hne (congrArg (recordOf C y) h)
    · exact h (legal C hy i j)
    · exact hne (congrArg (recordOf C y) h.symm)
    · exact h (legal C hy j i)
  · rw [card_image_of_injective _ (show Function.Injective (recordOf C y) from
      fun _ _ h => congrArg Prod.fst h), card_univ, Fintype.card_fin]

private lemma read_inputs {x : InputBits C} {y : Fin n → Bool} (hy : evaluates C x y)
    (i : {i // C.input i = true}) : y i.val = x i := by
  have h := hy.2 i.val
  rw [dite_eq_left i.property] at h
  exact h

private lemma decode_source (hn : 2 ≤ n) (I : Finset (SourceVertex n))
    (hi : (conflict C).IsIndepSet (I : Set (SourceVertex n))) (hc : I.card = n) :
    ∃ (x : InputBits C) (y : Fin n → Bool), evaluates C x y ∧ univ.image (recordOf C y) = I := by
  have inj : Set.InjOn Prod.fst (I : Set (SourceVertex n)) := by
    intro a ha b hb h
    by_contra hne
    exact hi ha hb hne ⟨hne, .inl (.inl h)⟩
  have onto : ∀ i : Fin n, ∃ a ∈ I, a.1 = i := by
    intro i
    exact surjOn_of_injOn_of_card_le Prod.fst (s := I) (t := univ)
      (fun a _ => mem_univ a.1) inj (by simp [hc]) (mem_univ i)
  choose a ha hi' using onto
  let y := fun i => (a i).2.1
  let x : InputBits C := fun i => y i.val
  have ok (i j : Fin n) (hne : i ≠ j) : obeys C (a i) (a j) := by
    have hd : a i ≠ a j := fun h => hne (by rw [← hi' i, h, hi'])
    by_contra bad
    exact hi (ha i) (ha j) hd ⟨hd, .inl (.inr bad)⟩
  have other (i : Fin n) : ∃ j, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,fun he => by have := congrArg Fin.val he; simp [h] at this⟩
    · exact ⟨⟨0,by omega⟩,fun he => h (congrArg Fin.val he)⟩
  have localOK (i : Fin n) :
      (a i).2.2 = (if C.input i then (false,false) else (y (C.left i), y (C.right i))) ∧
      (if h : C.input i = true then y i = x ⟨i,h⟩
       else y i = C.gate i (y (C.left i)) (y (C.right i))) := by
    by_cases h : C.input i = true
    · obtain ⟨j,hj⟩ := other i
      have hv := (ok i j hj).2
      rw [hi' i, ite_eq_left h] at hv
      rw [ite_eq_left h, dite_eq_left h]
      exact ⟨hv,rfl⟩
    · have hp := C.property i h
      have hl := (ok i (C.left i) hp.1.ne').2
      have hr := (ok i (C.right i) hp.2.ne').2
      rw [hi' i, ite_eq_right h] at hl hr
      have el : (a i).2.2.1 = y (C.left i) := hl.2.1 (hi' _).symm
      have er : (a i).2.2.2 = y (C.right i) := hr.2.2 (hi' _).symm
      rw [ite_eq_right h, dite_eq_right h]
      exact ⟨Prod.ext el er, by rw [← el, ← er]; exact hl.1⟩
  refine ⟨x,y,⟨?_,fun i => (localOK i).2⟩,?_⟩
  · obtain ⟨j,hj⟩ := other C.output
    exact (ok C.output j hj).1 (hi' _)
  · have he : recordOf C y = a := by
      funext i
      exact Prod.ext (hi' i).symm (Prod.ext rfl (localOK i).1.symm)
    rw [he]
    ext b
    constructor
    · intro hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact ha i
    · intro hb
      exact mem_image.mpr ⟨b.1,mem_univ _,inj (ha _) hb (hi' _)⟩

private lemma count_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    independentSize G k = #{I : Finset V | G.IsIndepSet (I : Set V) ∧ I.card = k} := by
  unfold independentSize
  congr 2

/-- The number of independent sets of size `n` in the conflict graph equals
the number of accepting input assignments of the `n`-wire circuit. At least
two wires ensure that each selected record is checked against another one. -/
theorem source_reduction {n : ℕ} (C : Circuit n) (hn : 2 ≤ n) :
    independentSize (conflict C) n = acceptingCount C := by
  classical
  rw [count_eq]
  unfold acceptingCount
  symm
  refine card_bij (fun x hx => univ.image (recordOf C (mem_filter.mp hx).2.choose)) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter]
    exact ⟨mem_univ _, encode C (mem_filter.mp hx).2.choose_spec⟩
  · intro x hx z hz he
    have hy := (mem_filter.mp hx).2.choose_spec
    have hw := (mem_filter.mp hz).2.choose_spec
    funext i
    rw [← read_inputs C hy i, ← read_inputs C hw i]
    have hm := mem_image_of_mem (recordOf C (mem_filter.mp hx).2.choose) (mem_univ i.val)
    rw [he] at hm
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    have hji : j = i.val := congrArg Prod.fst hj
    subst j
    exact congrArg (fun p => p.2.1) hj.symm
  · intro I hI
    rw [mem_filter] at hI
    obtain ⟨hi,hc⟩ := hI.2
    obtain ⟨x,y,hy,he⟩ := decode_source C hn I hi hc
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,y,hy⟩,?_⟩
    exact (congrArg (fun t => univ.image (recordOf C t))
      (deterministic C (Exists.choose_spec (show ∃ t, evaluates C x t from ⟨y,hy⟩)) hy)).trans he

end TreeChildCount
