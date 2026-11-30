```lean
import Library1.Foo
import Library2.Baz

import LocalFile1
import LocalFile2

open ThirdPartyFilewideImport

open LocalFilewideImport


namespace FilewideNamespace

/-!
# Headline description

More detailed module information.
-/


/- stuff -/


namespace SectionNamespace

/- section -/

end SectionNamespace


/- stuff -/


end FilewideNamespace


-- An optional non-namespaced export, like `main` or something

```
