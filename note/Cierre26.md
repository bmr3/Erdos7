# Revisión 26 · Qué se ha demostrado en Lean

El objetivo sigue siendo mostrar que el mínimo común múltiplo de los módulos de una cobertura impar con módulos distintos y mayores que uno tiene al menos diez factores primos distintos. La revisión 26 da un resultado condicional. La declaración [Stage26.comparisons](../Lean/Stage26.lean) se compiló en Lean 4.28.0 y se volvió a comprobar con `leanchecker`. El registro de axiomas de esa declaración contiene únicamente `propext`, `Classical.choice` y `Quot.sound`.

## Las tres premisas abiertas

| Premisa | Qué falta verificar | Lo que se obtiene |
|---|---|---|
| [LocalBridge26.OpenAxes](../independent26/Numeric26.lean) | Cotas de esquina, once términos del borde y subtotal de profundidad vertical positiva para los otros 208 grupos | Todas las piezas independientes sin máscara |
| [CommonCorner26.Fewer](../few26/Fewer26.lean) | La suma de la esquina certificada y los otros tres subtotales dentro del presupuesto testigo para cada una de las 15.275 marcas restantes | Junto con la anterior, las comparaciones iniciales |
| [Stage26.LaterTests](../Lean/Stage26.lean) | Cotas por tarifa en intermedias, ordinarias y secundarias, incluida la tarifa alta de la marca seleccionada cuando procede | Facturas ponderadas para las tres familias |

El resultado inicial [LocalBridge26.initial26](../independent26/First26.lean) sólo utiliza las dos primeras premisas. Las conclusiones son `InitialBills`, `SplitOrigins` y las dos familias de trabajos iniciales con sus curvas de continuación y el mínimo histórico del presupuesto. El teorema `Stage26.later` usa sólo la tercera premisa. Los tamaños de dominio de esta nota no representan porcentajes de una demostración del teorema de rango.

## Máximos iniciales

[PaidZero26](../independent26/PaidZero26.lean) incluye la prueba para el grupo 0 sin hipótesis de cotas numéricas. Son 10.920 comparaciones de rama. En la profundidad vertical cero, 24 representantes y acciones admisibles cubren los 140 vértices. Se comprueban las 12 capas a la vez en 468 campos de 128 bits. En profundidad vertical positiva se reúnen ocho niveles y 39 tarifas en 312 campos. El kernel verifica los precios antes y después del incremento, los límites que evitan acarreos y el redondeo de cada capa por separado. El resultado alcanza también el presupuesto normalizado y cualquier marca fija del grupo 0.

La [reducción por coordenadas](../independent26/Fiber26.lean) toma el importe mínimo en cada conjunto no vacío de posiciones sin máscara con la misma coordenada normalizada. En la esquina se usa el vértice completo. Para las once capas restantes de profundidad vertical cero bastan columna y bloque. El subtotal de las 96 capas restantes depende sólo de la fila. `iff_split` demuestra ambas implicaciones. La [integración](Integration26.md) verifica el transporte por el normalizador y el uso de la selección original para las 7.998 posiciones enmascaradas contando ambas ramas.

El recuento externo de [count26.py](../independent26/count26.py) deja 1.566.162 posiciones con rama fuera del grupo 0. Se agrupan en 876.222 esquinas, 253.506 pares de columna y bloque y 39.078 filas. Evaluar por separado las capas de esas coordenadas daría 7.416.276 máximos. La equivalencia es formal. Esos cuatro recuentos de coordenadas y máximos proceden de Python.

## Marca común

La [prueba de la esquina](../common26/README.md) cubre incondicionalmente las 2.808 entradas por 280 marcas. Al usar cotas independientes para las otras 107 capas, 18 entradas no disponían de columna sin máscara. Primero se conservaron sus 5.040 marcas, dando una lista de 21.357. Los certificados de los grupos 1719 y 1775 sustituyen las columnas ausentes y dejan 16.369. El [refinamiento de marca fija](../few26/README.md) verifica cien casos frecuentes y descarta otros 1.094. El kernel demuestra `newJobs.length = 15275`. Para las marcas fuera de la lista, `outside_fewer` sigue usando las cotas independientes. La reducción del 98,06 % se refiere a la lista común bajo esa hipótesis.

## Tarifas posteriores y rango

La [prueba de las colas](../later26/README.md) cubre los 2.216 certificados en las 140 posiciones y las tres familias. La tarifa 134 se verifica en diez claves intermedias, con 1.400 máximos y 392.000 comparaciones por marca. Para esas claves se restaura el componente 34 y la cola en la suma. Aún se requieren 39 componentes y la tarifa alta. Se identifican también los 3.744 coeficientes de continuación, las claves de las 209 entradas intermedias, el orden de las 1.900 ordinarias y las 1.502 columnas secundarias con sus marcas. Los [lemas de identificación](LaterBridge26.md) precisan cuáles son las igualdades de las fuentes históricas que faltan.

Para [Closure23](../Lean/Closure23.lean) aún hace falta instanciar las curvas y las capas del desarrollo completo y pasar de `Separate` a `Columns`. La [plantilla](../checks/rank_from_jobs26.lean.in) conserva explícitamente las premisas iniciales y `Later21`. Sólo se probó la preparación de sus fuentes. Además, `Later21.middle` exige la estimación superior de `Corner.Remaining21`. Acotar la factura exacta no basta para acotar esa estimación. No hay una instancia incondicional comprobada de `rank_ten23`.

## Reproducción

Se requieren Bash, Python 3 con NumPy, GNU coreutils, tar, xz, Lean 4.28.0 y Mathlib de la misma versión con rutas absolutas en `LEAN_PATH`. Desde la raíz del repositorio se pueden ejecutar las siguientes órdenes.

~~~bash
GENERATE_ONLY=1 bash checks/reproduce26.sh
python3 independent26/count26.py
JOBS=1 bash checks/reproduce26.sh
~~~

La primera orden regenera fuentes y contrasta sus huellas. La segunda calcula los tamaños externos. La tercera compila la cadena aislada, con las etapas de la revisión 25. Para repetir comprobaciones adicionales se puede añadir `REPLAY=1`. Los guiones generan las fuentes voluminosas en directorios temporales a partir de archivos del repositorio. No se necesitan objetos compilados por el autor.

La comprobación realizada fue por etapas, reutilizando objetos de la revisión 25. Se regeneraron las fuentes con los archivos de entrada disponibles y se cotejaron sus huellas. El manifiesto general conserva las huellas anteriores de los archivos intactos. No se ejecutó una reconstrucción completa desde un clon limpio ni la compilación con el árbol histórico de `Closure23`.

Los registros cubren [el grupo 0](../logs/Independent26.log), [las marcas](../common26/checked.log), [el refinamiento](../few26/checked.log), [la integración inicial](../logs/Integration26.log), [las colas y la tarifa 134](../logs/Later26.log), [las facturas](../logs/Billing26.log), [las columnas](../logs/Leaf26.log) y [el ensamblaje](../logs/Stage26.log).
