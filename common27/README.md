# Revisión 27 de las marcas comunes

El directorio reúne comprobaciones hechas por el kernel de Lean 4.28.0. Las tablas de entrada y el significado geométrico de cada importe son los de las revisiones 25 y 26.

## Candidatos de columna

Para las once capas con u positivo y v igual a cero, se mantienen las 100 combinaciones de grupo, columna, bloque y marca de la revisión 26. Se añaden **1.500 combinaciones** en quince módulos. `Common27.sound_pool` reúne los certificados de las 1.600 combinaciones. El criterio `Masked26.accepted` comprueba los numeradores en las 39 tarifas. Una combinación puede servir para más de una entrada.

## Descuentos verticales

Para u igual a cero y v positivo, la fila objetivo determina los factores. La fila de la marca permanece fija dentro de las cuatro proyecciones. En cada grupo de prueba se verifican las 28 combinaciones de columna y bloque de esa fila, simultáneamente para las ocho alturas y las 39 tarifas. `Common27.certifiedRows` reúne **cuatro grupos** de prueba. Se verifican cotas superiores para cada posición, para cada columna, para cada bloque y para la fila completa.

La cota inferior del máximo independiente se obtiene exhibiendo otra posición y una celda donde concentrar el incremento. La desigualdad `Vertical27.deduct` demuestra que la diferencia de los numeradores, tras aplicar los multiplicadores y redondear hacia abajo, permite rebajar la cota independiente. `Common27.applyCredit` usa ese ahorro en las ocho capas y conserva las otras cotas independientes. La prueba verifica la coincidencia del grupo, la fila, la rama y la tarifa.

## Alcance del ensamblaje

`Common27.initial` deduce `OddCoverReplay25.InitialBills` de las cotas independientes `CommonCorner26.Splits IndependentData` y de `Common27.Pending`. Esta segunda premisa pide `Owed` para los trabajos de la lista `Common27.remaining`. Ambas premisas quedan abiertas en este módulo.

La lista se define en Lean con filtros que comprueban cada descuento contra la entrada y su presupuesto. Una comprobación fallida conserva el trabajo. El generador Python estima 12.538 trabajos tras la etapa de columna y 12.151 tras la vertical. **El kernel no ha certificado esos dos recuentos.** Los certificados individuales y la validez de las reglas de descuento se comprueban por separado del recuento.

## Reproducción

Se requieren los tres directorios de objetos de la revisión 26, Lean 4.28.0, Mathlib en rutas absolutas de LEAN_PATH y Python con NumPy. El último directorio es opcional, debe estar vacío y permite conservar los objetos generados.

~~~bash
GENERATE_ONLY=1 bash common27/check27.sh
bash common27/check27.sh "$initial" "$common" "$few" "$common27"
~~~

La primera orden comprueba los hashes de los 20 módulos generados sin usar objetos compilados. La compilación completa es secuencial. La opción `REPLAY=1` repite la comprobación de cuatro módulos con leanchecker.
