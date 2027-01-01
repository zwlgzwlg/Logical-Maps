# Isolating a row suffices for Tame Rigidity

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Lemma.** At an object of an action model, suppose that at each outgoing arrow and for each tuple at its destination, there is an admitted test rejecting just this tuple at this arrow and accepting everything elsewhere. Every weakly rigid field at this object is rigid.

Indeed let E be its present extension. At each arrow its extension contains the direct image of E by persistence and cannot have any extra tuple by the stipulated test and weak inextensibility. Exact images compose. Thus at any destination and any continuation the extension is the exact image of the destination extension. This gives persistence and weak inextensibility there.

**Application.** The existing [countably pinned one-hot sections](countably-pinned-one-hot-sections.html) isolate every arrow, at both A and B. All current extensions and all extensions at a single isolated arrow are allowed. Hence necessary Tame Rigidity holds. In particular even Atomicity, Gallin Extensional Comprehension and Tame Rigidity together do not imply Plenitude.

For completeness, Rigid Power holds throughout too. It suffices to lift rigid parts across the generating arrows, since they transport forward and such lifts then compose. Along a section f from A to B lift a rigid part of fF by applying the projection π. This is a rigid part of F since πf is identity. Applying f again recovers the original part. Indeed its extension consists of f-images by the lemma applied to F, and fπ fixes those tuples. Coextensive rigid fields coincide.

Conversely take a rigid F at B and a rigid part Y of πF at A. At B take the members of F whose projections belong to Y, and after π use Y and all its continuations. This is admitted since the identity row is isolated and a pin for Y pulls back along π. It is exact at π by surjectivity of the projection from the current members of F onto those of πF, and exact thereafter. Hence it is rigid and is the required lift. The property of rigid parts now has exact images, proving rigidity. Necessary Weakly Rigid Power follows by necessary Tame Rigidity.
