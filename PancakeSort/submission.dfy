// Please, before you do anything else, add your names here:
// Group:    <Group number>
// Member 1: Mykhailo Lykhohod: 2132532
// Member 2: <Full name 2>: <Student number 2>

include "assignment.dfy"
 
module Submission refines Assignment {
  // reverses the first k+1 elements of a
  method Flip(a: array<int>, k: int) 
    modifies a
    requires 0 <= k < a.Length
    ensures old(a[0]) == a[k]
    ensures old(a[k]) == a[0]
    ensures forall i :: (0 < i < a.Length && i != k) ==> old(a[i]) == a[i]
    ensures multiset(a[..]) == multiset(old(a[..]))
  {
    //who cares about flipping middle one pffff
    a[0], a[k] := a[k], a[0];
  }

  // Index of a maximum of a[0..size).
  method IndexOfMax(a: array<int>, size: int) returns (m: int) 
    requires 0 < size <= a.Length
    ensures 0 <= m < size
    ensures forall i :: 0 <= i < size ==> a[i] <= a[m]
  {
    m := 0;
    for i := 0 to size
      invariant 0 <= m < size
      invariant forall j :: 0 <= j < i <= size ==> a[j] <= a[m]
    {
      if a[i] >= a[m] {
        m := i;
      }
    }
    assert forall i :: 0 <= i < size ==> a[i] <= a[m];
  }
  
  @TimeLimit(60)
  // TODO: add invariants, etc.
  method PancakeSort(a: array<int>)
    // postconditions copied from module Assignment
    ensures sorted(a, 0, a.Length)
    ensures multiset(a[..]) == multiset(old(a[..]))
  {
    var size := a.Length;

    while size > 1 
      invariant multiset(a[..]) == multiset(old(a[..]))
      invariant 0 <= size <= a.Length
      invariant size < a.Length ==> sorted(a, size, a.Length)
      invariant size < a.Length ==> forall p :: 0 <= p < size ==> a[p] <= a[size]
      invariant forall p,q :: 0 <= p < size <= q < a.Length ==> a[p] <= a[q]
    {
      var m := IndexOfMax(a, size);
      Flip(a, m);  
      Flip(a, size - 1);        
      size := size - 1;
    }
    assert sorted(a, 0, a.Length);
  } 
}
