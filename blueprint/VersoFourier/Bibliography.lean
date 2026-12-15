import VersoManual
import VersoManual.Bibliography
import VersoBlueprint

/-!
# Bibliography

The papers cited by the chapters. Fourier's book is a source document rather than a
citation: Verso's bibliography has no book entries yet.
-/

open Verso.Genre.Manual

namespace VersoFourier.Bib

@[bib "dirichlet1829"]
def dirichlet1829 : Bibliography.Citable := Bibliography.Citable.article
  { title := inlines!"Sur la convergence des séries trigonométriques qui servent à représenter une fonction arbitraire entre des limites données"
  , authors := #[inlines!"P. G. Lejeune Dirichlet"]
  , journal := inlines!"Journal für die reine und angewandte Mathematik"
  , year := 1829
  , month := none
  , volume := inlines!"4"
  , number := inlines!""
  , pages := some (157, 169)
  }

@[bib "wilbraham1848"]
def wilbraham1848 : Bibliography.Citable := Bibliography.Citable.article
  { title := inlines!"On a certain periodic function"
  , authors := #[inlines!"Henry Wilbraham"]
  , journal := inlines!"The Cambridge and Dublin Mathematical Journal"
  , year := 1848
  , month := none
  , volume := inlines!"3"
  , number := inlines!""
  , pages := some (198, 201)
  }

@[bib "gibbs1898"]
def gibbs1898 : Bibliography.Citable := Bibliography.Citable.article
  { title := inlines!"Fourier's series"
  , authors := #[inlines!"J. Willard Gibbs"]
  , journal := inlines!"Nature"
  , year := 1898
  , month := some inlines!"December"
  , volume := inlines!"59"
  , number := inlines!""
  , pages := some (200, 200)
  }

@[bib "gibbs1899"]
def gibbs1899 : Bibliography.Citable := Bibliography.Citable.article
  { title := inlines!"Fourier's series"
  , authors := #[inlines!"J. Willard Gibbs"]
  , journal := inlines!"Nature"
  , year := 1899
  , month := some inlines!"April"
  , volume := inlines!"59"
  , number := inlines!""
  , pages := some (606, 606)
  }

@[bib "hewitt1979"]
def hewitt1979 : Bibliography.Citable := Bibliography.Citable.article
  { title := inlines!"The Gibbs–Wilbraham phenomenon: an episode in Fourier analysis"
  , authors := #[inlines!"Edwin Hewitt", inlines!"Robert E. Hewitt"]
  , journal := inlines!"Archive for History of Exact Sciences"
  , year := 1979
  , month := none
  , volume := inlines!"21"
  , number := inlines!"2"
  , pages := some (129, 160)
  }

end VersoFourier.Bib
